-- Prove2me | Theorems.hex_9c.hex_05.Thm_KDistinctLB_lemma_3_12
-- name    : KDistinctLB.lemma_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:32.552242+00:00
-- url     : https://prove2.me/theorems/9c052c73-eb81-5f32-874f-477f7391e57e
-- title:
--   Lemma 3.12 — success probability of a nearly strongly anti-concentrated final state
-- statement:
--   Let the input distribution be a probability distribution and let an algorithm make $T$ queries. If its final state decomposes as $\Upsilon\psi'_T=u+v$ with $\|u\|\le\delta$ and $v$ strongly $\gamma$-anti-concentrated, then its success probability is at most $(\gamma+\delta)^2$.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: 0 < γ < 1 (Definition 3.8) → any real γ ≥ 0; reason: the statement holds for every γ ≥ 0 by the same proof; this lets O(1/n)- and O(1/√n)-anti-concentration be stated for all n
--   - generalization: p a probability distribution with all p_μ > 0 → p a probability distribution (p_μ > 0 not assumed); reason: the proof does not use p_μ > 0
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 17, Lemma 3.12

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Lemma 3.12** (Success Probability of the Algorithm; arXiv:2604.05133v2, p. 17). If the final
state decomposes as `Υψ'_T = u + v` with `‖u‖ ≤ δ` and `v` strongly `γ`-anti-concentrated, then
the success probability of the algorithm is at most `(γ + δ)²`. -/
theorem lemma_3_12 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : P.IsDistribution) (A : QueryAlg n q W R) (T : ℕ) (γ δ : ℝ) (hγ : 0 ≤ γ)
    (u v : EuclideanSpace ℂ (I × Reg n q W)) (huv : app (liftA P.Ups) (A.psi' T) = u + v)
    (hu : ‖u‖ ≤ δ) (hv : P.IsStronglyAC γ v) :
    P.successProb A T ≤ (γ + δ) ^ 2 := by sorry

end KDistinctLB
