-- Prove2me | Theorems.hex_c0.hex_3e.Thm_PositivityTheory_ThKEnd_Grp_Tri_grp
-- name    : PositivityTheory.ThKEnd.Grp.Tri.grp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:24.49868+00:00
-- url     : https://prove2.me/theorems/c03e4ed7-2824-4cf2-85eb-284373d24aa6
-- title:
--   Tri: grp
-- statement:
--   The Tri construction uses the grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L208-L211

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

theorem PositivityTheory.ThKEnd.Grp.Tri.grp {x y : Matrix n n R} (hx : Tri e f (x - 1)) (hy : Tri e f (y - 1)) :
    Tri e f (x * y - 1) ∧ (x * y - 1) * f = (x - 1) * f + (y - 1) * f := by sorry
