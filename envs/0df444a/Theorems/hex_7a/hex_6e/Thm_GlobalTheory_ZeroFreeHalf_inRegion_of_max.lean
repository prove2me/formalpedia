-- Prove2me | Theorems.hex_7a.hex_6e.Thm_GlobalTheory_ZeroFreeHalf_inRegion_of_max
-- name    : GlobalTheory.ZeroFreeHalf.inRegion_of_max
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:20:18.631543+00:00
-- url     : https://prove2.me/theorems/7a6e73e2-a2ae-59b5-9055-e608fc3a1d88
-- title:
--   Zero Free Half: in Region of max
-- statement:
--   The Zero Free Half construction uses the in Region of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NeOneOfIsPrimitive.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NeOneOfIsPrimitive.lean#L8-L28

import Mathlib
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_d9.hex_06.Def_Formalism_LandauZeroFreeBounds_Statement
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NeOneOfIsPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open GlobalTheory GlobalTheory.ZeroFreeHalf

theorem GlobalTheory.ZeroFreeHalf.inRegion_of_max {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) {ρ : ℂ}
    (h : 1 - c / 2 / Real.log (max (N : ℝ) (N * |ρ.im|)) ≤ ρ.re) : Formalism.ZeroFreeDirichlet.InRegion c N ρ := by sorry
