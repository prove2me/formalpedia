-- Prove2me | Theorems.hex_8f.hex_4c.Thm_PositivityTheory_ThKEnd_Grp_ex_unit
-- name    : PositivityTheory.ThKEnd.Grp.ex_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:21.876754+00:00
-- url     : https://prove2.me/theorems/8f4c97d3-6049-500f-bd3d-3f8d5d8c3b51
-- title:
--   Grp: ex unit
-- statement:
--   The Grp construction uses the ex unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L143-L155

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}

theorem PositivityTheory.ThKEnd.Grp.ex_unit {x : Matrix n n R} (h : x * x * x = 0) (hs : xᵀ * J + J * x.map c = 0) : (ex A x)ᵀ * J * (ex A x).map c = J := by sorry
