-- Prove2me | Theorems.hex_82.hex_7b.Thm_ExactEmbezzlement_theorem_3_4
-- name    : ExactEmbezzlement.theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:14.694917+00:00
-- url     : https://prove2.me/theorems/827b5c61-8585-5203-ab45-f4a0d8f475b2
-- title:
--   Theorem 3.4 — the unique state on $\mathcal O_d\otimes_{\max}\mathcal O_d$
-- statement:
--   There is a unique state $s$ on $\mathcal O_d\otimes_{\max}\mathcal O_d$ with
--   $$s(v_i\otimes w_j)=\delta_{ij}\,\alpha_i\qquad(0\le i,j\le d-1).$$
--   Moreover, if $(R,T,\psi)$ is a bipartite exact embezzlement protocol for $\varphi$ in $(M,M',H)$ whose marginals on $M$ and $M'$ are faithful, and $V_i=R_{i0}^*$, $W_j=T_{j0}^*$, then the unital $*$-homomorphism $\pi:\mathcal O_d\otimes_{\max}\mathcal O_d\to B(H)$ with $\pi(v_i\otimes1)=V_i$, $\pi(1\otimes w_j)=W_j$ satisfies $s(X)=\langle\pi(X)\psi,\psi\rangle$ for all $X$.
--
--   Differences from the source:
--   - encoding: O_d ⊗_max O_d with generators v_i ⊗ 1, 1 ⊗ w_j → every unital C*-algebra A with two commuting Cuntz families v, w universal for commuting pairs (`IsCuntzMaxTensor`), v_i ⊗ w_j = v_i w_j; reason: the maximal tensor product of two universal algebras is universal for pairs of commuting representations; existence is `cuntz_max_tensor_exists`
--   - encoding: the unital *-homomorphism π given by π(v_i ⊗ 1) = V_i, π(1 ⊗ w_j) = W_j → some unital *-homomorphism π : A → B(H) with these values; reason: such π exists by universality and is unique
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 3.4, p. 20 (PDF page 20)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_1e.hex_2a.Def_ExactEmbezzlement_Cuntz

open scoped InnerProductSpace

namespace ExactEmbezzlement

universe u

/-- Theorem 3.4 (arXiv:2605.22713v2, p. 20), for every presentation `(A, v, w)` of
`O_d ⊗_max O_d` (`v_i = v_i ⊗ 1`, `w_j = 1 ⊗ w_j`, so `v_i ⊗ w_j = v_i w_j`): there is a unique
state `s` with `s(v_i ⊗ w_j) = δ_ij α_i`; and for every bipartite protocol `(R, T, ψ)` whose
marginals on `M` and `M'` are faithful, the unital `*`-homomorphism `π` with `π(v_i ⊗ 1) = R_{i0}^*`
and `π(1 ⊗ w_j) = T_{j0}^*` satisfies `s(X) = ⟨π(X)ψ, ψ⟩`. -/
theorem theorem_3_4 {d : ℕ} (φ : SchmidtState d) (A : Type u) [CStarAlgebra A]
    (v w : Fin d → A) (hA : IsCuntzMaxTensor A v w) :
    ∃ s : A →ₗ[ℂ] ℂ,
      (IsState s ∧ ∀ i j, s (v i * w j) = if i = j then ((φ.α i : ℝ) : ℂ) else 0) ∧
      (∀ s' : A →ₗ[ℂ] ℂ, (IsState s' ∧ ∀ i j, s' (v i * w j) =
        if i = j then ((φ.α i : ℝ) : ℂ) else 0) → s' = s) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) (R T : BlockMat d H) (ψ : H),
        IsBipartite M φ R T ψ → IsFaithful (M : Set (H →L[ℂ] H)) ψ →
        IsFaithful (M.commutant : Set (H →L[ℂ] H)) ψ →
        ∃ π : A →⋆ₐ[ℂ] (H →L[ℂ] H), (∀ i, π (v i) = star (R i φ.zero)) ∧
          (∀ j, π (w j) = star (T j φ.zero)) ∧ ∀ X, s X = marginal ψ (π X) := by sorry

end ExactEmbezzlement
