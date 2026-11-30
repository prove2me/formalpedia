-- Prove2me | Theorems.hex_88.hex_a4.Thm_UpperTheory_sum_log_mul_max_zero_le_of_odd_addOrderOf
-- name    : UpperTheory.sum_log_mul_max_zero_le_of_odd_addOrderOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:21:17.046042+00:00
-- url     : https://prove2.me/theorems/88a4d634-75e7-50c1-87e0-ec0ebb9d55fc
-- title:
--   Upper Theory: sum log mul max zero le of odd add Order Of
-- statement:
--   The Upper Theory construction uses the sum log mul max zero le of odd add Order Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/SumLogMulMaxZeroLeOfOddAddOrderOf.lean#L101-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/SumLogMulMaxZeroLeOfOddAddOrderOf.lean#L101-L170

import Mathlib
import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_SizeDel
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_fa.hex_c3.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogMulMaxZeroLeOfOddAddOrderOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical

theorem UpperTheory.sum_log_mul_max_zero_le_of_odd_addOrderOf :
    ∀ (ce : ErrC) (eps Ct CGam Cc CT2 : ℝ) (PK : List ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ x0 : ℝ,
    ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L), PI.SzEatI.Uni eps Ct CGam Cc CT2 PK D L P → x0 ≤ L.sc.x → Formalism.MainNotions.SizesAt L →
    ∀ j ∈ SizeData₂.lifts D, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ IsResidueClassZero D p ∧ Odd (addOrderOf (hP D p)) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n) →
    ∑ p ∈ S, Real.log p * max 0 (((D.R.k : ℝ) - 1) * (∑ z ∈ kindBC D p, wPl D j z) / (p : ℝ) ^ 3 +
        ce.c6 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a) ≤
      C * (D.R.f : ℝ) * L.sc.b * Real.log (L.sc.X'' D.R.n) := by sorry
