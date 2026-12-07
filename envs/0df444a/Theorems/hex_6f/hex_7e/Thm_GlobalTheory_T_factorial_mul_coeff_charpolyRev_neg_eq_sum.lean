-- Prove2me | Theorems.hex_6f.hex_7e.Thm_GlobalTheory_T_factorial_mul_coeff_charpolyRev_neg_eq_sum
-- name    : GlobalTheory.T.factorial_mul_coeff_charpolyRev_neg_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:07.043762+00:00
-- url     : https://prove2.me/theorems/6f7e69c1-dc59-5323-94df-d44f6ecee7ed
-- title:
--   T: factorial mul coeff charpoly Rev neg eq sum
-- statement:
--   The T construction uses the factorial mul coeff charpoly Rev neg eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulCoeffCharpolyRevNegEqSum
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_70.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulCoeffCharpolyRevNegEqSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.factorial_mul_coeff_charpolyRev_neg_eq_sum : ∀ {A : Type} [CommRing A] {r : Type} [Fintype r] [DecidableEq r] (M : Matrix r r A) (n : ℕ), (n.factorial : A) * (Matrix.charpolyRev (-M)).coeff n = ∑ p : Fin n → r, ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : A) * ∏ i, M (p i) (p (π i)) := by sorry
