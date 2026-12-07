-- Prove2me | Theorems.hex_4c.hex_2c.Thm_PositivityTheory_ThKG_Loc_Bump_bumpB_fin
-- name    : PositivityTheory.ThKG.Loc.Bump.bumpB_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:51.452456+00:00
-- url     : https://prove2.me/theorems/4c2cbade-401c-55f8-bfdc-f734b78d7da2
-- title:
--   Bump: bump B fin
-- statement:
--   The Bump construction uses the bump B fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/BumpAFin.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/BumpAFin.lean#L11-L12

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

theorem PositivityTheory.ThKG.Loc.Bump.bumpB_fin (h₁ : StabEx) (h₂ : ArchOp) (h₃ : Slice) (h₄ : ArchUniq) (h₅ : SchInt) (h₆ : MixAB) : BumpB := by sorry
