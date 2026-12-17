; Installateur Gamershood (Windows 10 / 11, sans droits administrateur)
; - programme dans %LOCALAPPDATA%\SallePS\app, données dans %LOCALAPPDATA%\SallePS (jamais touchées)
; - arrête l'ancienne version (Python ou .exe) avant de remplacer les fichiers
; - /UPDATE=1 : mise à jour silencieuse lancée par le logiciel lui-même

#ifndef AppVersion
  #define AppVersion "dev"
#endif

[Setup]
AppId={{6B2E4C1A-7F3D-4E8B-9A15-3C7D2F8E1B40}
AppName=Gamershood
AppVersion={#AppVersion}
AppVerName=Gamershood {#AppVersion}
AppPublisher=Gamershood
DefaultDirName={localappdata}\SallePS\app
DisableDirPage=yes
DisableProgramGroupPage=yes
DisableReadyPage=yes
DisableWelcomePage=yes
PrivilegesRequired=lowest
OutputDir=Output
OutputBaseFilename=Gamershood-Setup
SetupIconFile=..\salle-ps.ico
UninstallDisplayIcon={app}\Gamershood.exe
UninstallDisplayName=Gamershood
Compression=lzma2
SolidCompression=yes
WizardStyle=modern
CloseApplications=force
RestartApplications=no
ShowLanguageDialog=no

[Languages]
Name: "fr"; MessagesFile: "compiler:Languages\French.isl"

[Files]
Source: "..\dist\Gamershood\*"; DestDir: "{app}"; Flags: recursesubdirs createallsubdirs ignoreversion
Source: "..\salle-ps.ico"; DestDir: "{app}"; Flags: ignoreversion
Source: "..\LISEZ-MOI.txt"; DestDir: "{localappdata}\SallePS"; Flags: ignoreversion

[InstallDelete]
; anciennes bibliothèques du programme (pas les données)
Type: filesandordirs; Name: "{app}\_internal"
; ancienne version Python
Type: files; Name: "{localappdata}\SallePS\salle_ps.py"
Type: files; Name: "{localappdata}\SallePS\index.html"
Type: filesandordirs; Name: "{localappdata}\SallePS\__pycache__"
Type: files; Name: "{userdesktop}\Salle PlayStation.lnk"
Type: files; Name: "{userprograms}\Salle PlayStation.lnk"
Type: files; Name: "{userstartup}\Salle PlayStation.lnk"

[Icons]
Name: "{userdesktop}\Gamershood"; Filename: "{app}\Gamershood.exe"; WorkingDir: "{app}"; IconFilename: "{app}\salle-ps.ico"
Name: "{userprograms}\Gamershood"; Filename: "{app}\Gamershood.exe"; WorkingDir: "{app}"; IconFilename: "{app}\salle-ps.ico"
Name: "{userstartup}\Gamershood"; Filename: "{app}\Gamershood.exe"; WorkingDir: "{app}"; IconFilename: "{app}\salle-ps.ico"

[Run]
Filename: "{app}\Gamershood.exe"; WorkingDir: "{app}"; Flags: nowait; Check: not IsUpdate
Filename: "{app}\Gamershood.exe"; Parameters: "--no-window"; WorkingDir: "{app}"; Flags: nowait; Check: IsUpdate

[Messages]
fr.FinishedLabel=Gamershood est installé.%n%nSi Windows demande l'accès au réseau : clique sur « Autoriser », sinon les téléphones de la salle ne pourront pas ouvrir l'appli.%n%nتم التثبيت. إذا طلب Windows السماح بالشبكة: اضغط « Autoriser ».

[Code]
function IsUpdate: Boolean;
begin
  Result := ExpandConstant('{param:UPDATE|0}') = '1';
end;

function AppAlive: Boolean;
var
  H: Variant;
  Code: Integer;
  Txt: String;
begin
  Result := False;
  try
    H := CreateOleObject('WinHttp.WinHttpRequest.5.1');
    H.SetTimeouts(1500, 1500, 1500, 1500);
    H.Open('GET', 'http://127.0.0.1:8080/api/ping', False);
    H.Send('');
    Code := H.Status;
    Txt := H.ResponseText;
    Result := (Code = 200) and (Pos('salle-ps', Txt) > 0);
  except
    Result := False;
  end;
end;

procedure QuitApp;
var
  H: Variant;
  I: Integer;
begin
  if not AppAlive then
    Exit;
  try
    H := CreateOleObject('WinHttp.WinHttpRequest.5.1');
    H.SetTimeouts(3000, 3000, 5000, 5000);
    H.Open('POST', 'http://127.0.0.1:8080/api/quit', False);
    H.SetRequestHeader('Content-Type', 'application/json');
    H.Send('{}');
  except
  end;
  for I := 1 to 40 do
  begin
    if not AppAlive then
      Break;
    Sleep(500);
  end;
  Sleep(1500);
end;

function PrepareToInstall(var NeedsRestart: Boolean): String;
begin
  QuitApp;
  if AppAlive then
    Result := 'L''ancienne version de Gamershood tourne encore. Ferme-la (fenêtre noire) puis relance l''installation.'
  else
    Result := '';
end;

function InitializeUninstall: Boolean;
begin
  QuitApp;
  Result := True;
end;
