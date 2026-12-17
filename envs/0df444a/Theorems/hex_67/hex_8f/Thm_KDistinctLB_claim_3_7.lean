-- Prove2me | Theorems.hex_67.hex_8f.Thm_KDistinctLB_claim_3_7
-- name    : KDistinctLB.claim_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:01.277139+00:00
-- url     : https://prove2.me/theorems/678f487b-209c-585f-be17-3ad9b91fc4ae
-- title:
--   Claim 3.7 — success probability equals $\|\Pi\Upsilon\psi'_T\|^2$
-- statement:
--   For a hidden computational problem with nonnegative input probabilities and an algorithm making $T$ queries with final measurement $\{\Pi_\rho\}$, the average-case success probability (3.21) equals
--   $$\|\Pi\Upsilon\psi'_T\|^2,\qquad \Pi=\sum_{\rho\in R}M_\rho\otimes\Pi_\rho,$$
--   and $\Pi$ is an orthogonal projector (Hermitian and idempotent).
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p a probability distribution with all p_μ > 0 → p_{μ,y} ≥ 0; reason: the identity uses only nonnegativity of the weights
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 16, Claim 3.7

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Claim 3.7** (arXiv:2604.05133v2, p. 16). The total (average-case) success probability
(3.21) of an algorithm making `T` queries equals `‖ΠΥψ'_T‖²`, where
`Π = Σ_{ρ∈R} M_ρ ⊗ Π_ρ : Y ⊗ A → Y ⊗ A` is an orthogonal projector (Eq. (3.31)). -/
theorem claim_3_7 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : ∀ j, 0 ≤ P.prob j) (A : QueryAlg n q W R) (T : ℕ) :
    P.successProb A T = ‖app (P.PiOp A.meas) (app (liftA P.Ups) (A.psi' T))‖ ^ 2 ∧
      (P.PiOp A.meas).IsHermitian ∧ P.PiOp A.meas * P.PiOp A.meas = P.PiOp A.meas := by sorry

end KDistinctLB
