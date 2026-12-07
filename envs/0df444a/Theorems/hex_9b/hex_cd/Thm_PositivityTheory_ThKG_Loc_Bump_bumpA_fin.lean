-- Prove2me | Theorems.hex_9b.hex_cd.Thm_PositivityTheory_ThKG_Loc_Bump_bumpA_fin
-- name    : PositivityTheory.ThKG.Loc.Bump.bumpA_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:50.622296+00:00
-- url     : https://prove2.me/theorems/9bcd662b-dfc7-5c78-a6a4-e1c1b66ba648
-- title:
--   Bump: bump A fin
-- statement:
--   The Bump construction uses the bump A fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/BumpAFin.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/BumpAFin.lean#L8-L9

import Definitions.hex_46.hex_40.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAOf
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_b9.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKF

theorem PositivityTheory.ThKG.Loc.Bump.bumpA_fin (h₁ : StabEx) (h₂ : ArchOp) (h₃ : Slice) (h₄ : ArchUniq) (h₅ : SchInt) (h₆ : MixAB) : BumpA := by sorry
