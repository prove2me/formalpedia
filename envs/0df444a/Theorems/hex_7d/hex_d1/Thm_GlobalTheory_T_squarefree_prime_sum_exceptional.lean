-- Prove2me | Theorems.hex_7d.hex_d1.Thm_GlobalTheory_T_squarefree_prime_sum_exceptional
-- name    : GlobalTheory.T.squarefree_prime_sum_exceptional
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:05.754129+00:00
-- url     : https://prove2.me/theorems/7dd125c4-4ef0-4cfe-aab0-89b0ec457c26
-- title:
--   T: squarefree prime sum exceptional
-- statement:
--   The T construction uses the squarefree prime sum exceptional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptionalStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptionalStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.squarefree_prime_sum_exceptional : GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ x : ℝ, x₀ ≤ x → ∀ m₀ a₀ : ℕ, 8 ∣ m₀ → 0 < m₀ → Nat.Coprime a₀ m₀ → ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m₀ ≤ Real.log X → x ^ (eps / 6) ≤ Real.log X → ∃ nStar : ℕ, ∀ s : ℕ, 1 < s → Squarefree s → Nat.Coprime s m₀ → (s : ℝ) ≤ x ^ (800 : ℝ) → s ≠ nStar → |(∑ p ∈ Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X, (jacobiSym (p : ℤ) s : ℝ)) / (Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X).card| ≤ C' * Real.exp (-c' * Real.log x ^ 2) := by sorry
