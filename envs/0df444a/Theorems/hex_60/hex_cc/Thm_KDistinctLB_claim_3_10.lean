-- Prove2me | Theorems.hex_60.hex_cc.Thm_KDistinctLB_claim_3_10
-- name    : KDistinctLB.claim_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:11.391154+00:00
-- url     : https://prove2.me/theorems/60cc6d8c-1606-5b00-9d20-94cc55883900
-- title:
--   Claim 3.10 — strong anti-concentration implies anti-concentration
-- statement:
--   If $\psi\in\mathcal Y\otimes\mathcal A$ is strongly $\gamma$-anti-concentrated, then it is $\gamma$-anti-concentrated: $\|(M_\rho\otimes I)\psi\|\le\gamma\|\psi\|$ for every $\rho\in R$.
--
--   Differences from the source:
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: 0 < γ < 1 (Definition 3.8) → any real γ ≥ 0; reason: the statement holds for every γ ≥ 0 by the same proof; this lets O(1/n)- and O(1/√n)-anti-concentration be stated for all n
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 17, Claim 3.10

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Claim 3.10** (arXiv:2604.05133v2, p. 17). If `ψ ∈ Y ⊗ A` is strongly `γ`-anti-concentrated,
then it is `γ`-anti-concentrated. -/
theorem claim_3_10 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R) (γ : ℝ)
    (hγ : 0 ≤ γ) (ψ : EuclideanSpace ℂ (I × Reg n q W)) (hψ : P.IsStronglyAC γ ψ) :
    P.IsACA γ ψ := by sorry

end KDistinctLB
