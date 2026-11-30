-- Prove2me | Theorems.hex_b6.hex_f6.Thm_GlobalTheory_zetaEulerProduct_ne_zero_one_add_mul_I
-- name    : GlobalTheory.zetaEulerProduct_ne_zero_one_add_mul_I
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:56:42.800808+00:00
-- url     : https://prove2.me/theorems/b6f6bc3e-3cdf-447a-9a60-8fc7ca941504
-- title:
--   Global Theory: zeta Euler Product ne zero one add mul I
-- statement:
--   The Global Theory construction uses the zeta Euler Product ne zero one add mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaEulerProductNeZeroOneAddMulI.lean#L28-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaEulerProductNeZeroOneAddMulI.lean#L28-L134

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasSumLogZetaSqMul
import Definitions.hex_c6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EulerProductNeZeroOneOfEntire
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaEulerProductNeZeroOneAddMulI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.zetaEulerProduct_ne_zero_one_add_mul_I : ∀ (ι : Type) (N : ι → ℕ), (∀ i, 2 ≤ N i) → (∀ σ : ℝ, 1 < σ → Summable fun i => (N i : ℝ) ^ (-σ)) → Nonempty ι → ∀ Z : ℂ → ℂ, Differentiable ℂ Z → (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * Complex.exp (∑' i, -Complex.log (1 - 1 * ((N i : ℕ) : ℂ) ^ (-s)))) → ∀ t : ℝ, t ≠ 0 → Z (1 + (t : ℂ) * Complex.I) ≠ 0 := by sorry
