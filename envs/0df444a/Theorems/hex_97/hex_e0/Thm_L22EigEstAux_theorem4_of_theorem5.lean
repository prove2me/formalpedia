-- Prove2me | Theorems.hex_97.hex_e0.Thm_L22EigEstAux_theorem4_of_theorem5
-- name    : L22EigEstAux.theorem4_of_theorem5
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:10:49.328483+00:00
-- url     : https://prove2.me/theorems/97e029f8-97a8-5a65-b7b9-7d2ddbbd7abd
-- title:
--   Algorithm 2 reduction: Theorem 5 implies Theorem 4
-- statement:
--   Algorithm 2 reduction for Theorem 4 of Menand--Waingarten. Assume the
--   formal statement of Theorem 5: there are constants `c₀, C` and a query algorithm
--   for matrices satisfying `BoundedRowNorm (sParam c ε) A` that uses
--   `C log^{3/2}(1/ε)/ε⁴` queries in a principal submatrix of side
--   `C log(1/ε)/ε²` and estimates every eigenvalue to `5ε‖A‖_F`.
--   Then there are `C', alg'` giving the dimension-free Theorem 4 guarantee:
--   for every symmetric `A` and `ε ∈ (0,1/2)`, with probability at least `2/3`,
--   `alg'` uses `C' log^{3/2}(1/ε)/ε⁴` queries in a principal submatrix of side
--   `C' log(1/ε)/ε²` and estimates every eigenvalue to `ε‖A‖_F`.
--
--   The proof is the paper's Section 3.2 preprocessing: apply Theorem 5 to the
--   stacked matrix `V A Vᵀ` (dimension `sn × sn`, `s = sParam c (ε/5)`), using
--   Claim 3.2 (row norms and bounded-row-norm property of `V A Vᵀ`) and Claim 3.3
--   (eigenvalues of `V A Vᵀ` are those of `A` plus zeros), then map queries on
--   `V A Vᵀ` back to entries of `A` and select the `n` largest-magnitude estimates.
--
--   Disclosure: the bridge's hypothesis is verbatim the platform statement of
--   `L22EigEst.theorem_5` and its conclusion is verbatim the platform target
--   `L22EigEst.theorem_4`. It is a reduction-only statement, not an independent
--   strengthening.
-- source:
--   Menand, Waingarten, Dimension-Free l2^2-Sampling Algorithms for Eigenvalue Estimation, STOC 2027 submission (manuscript sha256 b1f6adce...), Section 3.2, Algorithm 2 and proof of Theorem 4, p. 10-12. Disclosure: the bridge hypothesis is verbatim the platform statement of L22EigEst.theorem_5 and its conclusion is verbatim the platform statement of L22EigEst.theorem_4; the theorem isolates only the Algorithm 2 reduction step and is not an independent strengthening.

import Mathlib
import Definitions.hex_9d.hex_6d.Def_L22EigEst_BoundedRowNorm
import Definitions.hex_1c.hex_e1.Def_L22EigEst_QueryPlan
import Definitions.hex_ce.hex_d0.Def_WainwrightHDS_EigPert_gamma
import Definitions.hex_3f.hex_c3.Def_L22EigEst_rowSq
import Definitions.hex_d7.hex_be.Def_L22EigEst_stackV

set_option autoImplicit false
open L22EigEst WainwrightHDS.EigPert Matrix

namespace L22EigEstAux

/-- Algorithm 2 reduction (Menand--Waingarten, Section 3.2): the bounded-row-norm
algorithm of Theorem 5, applied to the stacked matrix `V A Vᵀ` with accuracy `ε/5`,
yields a dimension-free algorithm for Theorem 4. -/
theorem theorem4_of_theorem5
    (h5 : ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ, ∃ alg : QueryAlg,
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (ε : ℝ),
        0 < ε → ε < 1 / 4 → BoundedRowNorm (sParam c ε) A →
        (2 / 3 : ENNReal) ≤ (alg n ε (fun i => rowSq A i)).toOuterMeasure
          {P | (P.Q.card : ℝ) ≤ C * Real.log (1 / ε) ^ (3 / 2 : ℝ) / ε ^ 4 ∧
            (∃ T : Finset (Fin n), (T.card : ℝ) ≤ C * Real.log (1 / ε) / ε ^ 2 ∧ P.Q ⊆ T ×ˢ T) ∧
            ∀ i, |P.out (respond A P) i - gamma A hA i| ≤ 5 * ε * frob A}) :
    ∃ C : ℝ, ∃ alg : QueryAlg,
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (ε : ℝ),
        0 < ε → ε < 1 / 2 →
        (2 / 3 : ENNReal) ≤ (alg n ε (fun i => rowSq A i)).toOuterMeasure
          {P | (P.Q.card : ℝ) ≤ C * Real.log (1 / ε) ^ (3 / 2 : ℝ) / ε ^ 4 ∧
            (∃ T : Finset (Fin n), (T.card : ℝ) ≤ C * Real.log (1 / ε) / ε ^ 2 ∧ P.Q ⊆ T ×ˢ T) ∧
            ∀ i, |P.out (respond A P) i - gamma A hA i| ≤ ε * frob A} := by sorry

end L22EigEstAux
