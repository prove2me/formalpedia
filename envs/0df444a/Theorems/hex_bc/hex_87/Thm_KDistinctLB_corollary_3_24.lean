-- Prove2me | Theorems.hex_bc.hex_87.Thm_KDistinctLB_corollary_3_24
-- name    : KDistinctLB.corollary_3_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:32.391815+00:00
-- url     : https://prove2.me/theorems/bc875517-8628-5ced-8a2d-ea0b060e8b93
-- title:
--   Corollary 3.24 — knowledge upper bound
-- statement:
--   For a knowledge system $L^+$ and every $t$,
--   $$\|\Upsilon^+\psi'_t\|=\|\Upsilon^+\psi_t\|\le\sum_{j=0}^{t-1}\bigl(\|\Psi^\partial\psi'_j\|+\|\Psi^\partial\psi_{j+1}\|\bigr).$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 24, Corollary 3.24

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge

open Classical

namespace KDistinctLB

/-- **Corollary 3.24** (Knowledge Upper Bound; arXiv:2604.05133v2, p. 24). For a knowledge system
`L⁺`: `‖Υ⁺ψ'_t‖ = ‖Υ⁺ψ_t‖ ≤ Σ_{j=0}^{t-1} (‖Ψ^∂ψ'_j‖ + ‖Ψ^∂ψ_{j+1}‖)`. -/
theorem corollary_3_24 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) (A : QueryAlg n q W R) (t : ℕ) :
    ‖app (liftA (P.knowOp L)) (A.psi' t)‖ = ‖app (liftA (P.knowOp L)) (A.psi t)‖ ∧
      ‖app (liftA (P.knowOp L)) (A.psi t)‖ ≤
        ∑ j ∈ Finset.range t, (‖app (P.psiDel (W := W) L) (A.psi' j)‖ +
          ‖app (P.psiDel (W := W) L) (A.psi (j + 1))‖) := by sorry

end KDistinctLB
