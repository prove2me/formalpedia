-- Prove2me | Theorems.hex_4d.hex_42.Thm_SuperaddPerm_theorem_3_4
-- name    : SuperaddPerm.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:07.083657+00:00
-- url     : https://prove2.me/theorems/4d428b9a-a474-5cc1-afb8-ea985d6dc0a3
-- title:
--   Theorem 3.4 — exact Bell-state phenomenon $(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)(\psi^+_{r_N})=t\psi^+_k+(1-t)I_{k^2}/k^2$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity (for instance the clock family (88)). For every $N\ge2$ and every permutation tuple $\sigma_N$, with $r_N=k^2qm(N-1)\ell$ and $\Phi^\sigma_N(X)=\operatorname{Tr}_{E_N}(J_NXJ_N^*)$ for an isometry $J_N:\mathbb C^{r_N}\to\mathbb C^k\otimes E_N$ with $J_NJ_N^*=P^\sigma_N$ (Eq. (100)), such isometries exist and for each of them
--
--   $$(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)(\psi^+_{r_N})=t\psi^+_k+(1-t)\frac{I_{k^2}}{k^2},\qquad(126)$$
--
--   where $\bar\Phi^\sigma_N$ is the conjugate channel (isometry $\bar J_N$).
--
--   Differences from the source:
--   - generalization: the clock family (88) → any unitary family R satisfying the rectangle trace identity (115); reason: the proof uses only (116) through Lemma 3.3; the clock family is an instance (Lemma 3.2), and (133) on p. 21 and Section 4.4 apply it to every such family
--   - reading: Φ^σ_N defined by duality (99), equivalently by a chosen isometry J_N (100) → for every isometry J : ℂ^{r_N} → ℂ^k ⊗ E with J J* = P^σ_N (and such J exist), the Stinespring channels of J and J̄; reason: (100) identifies M^σ_N ≅ M_{r_N} through any such J_N; ψ⁺_{r_N} is the input under that identification
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 3.4, p. 20

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Theorem 3.4 (Exact Bell-state phenomenon), arXiv:2608.25961v2, p. 20. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity (the clock
family (88) is one such family). For every `N ≥ 2` and every permutation tuple `σ_N`, the
projection `P^σ_N` has an isometry `J_N : ℂ^{r_N} → ℂ^k ⊗ E_N` with `J_N J_N* = P^σ_N`,
`r_N = k²qm(N − 1)ℓ`, and for every such `J_N` the channel `Φ^σ_N(X) = Tr_{E_N}(J_N X J_N*)` and its
conjugate `Φ̄^σ_N` (isometry `J̄_N`) satisfy
`(Φ^σ_N ⊗ Φ̄^σ_N)(ψ⁺_{r_N}) = t ψ⁺_k + (1 − t) I_{k²}/k²` (126). -/
theorem theorem_3_4 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (∃ J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ,
        Jᴴ * J = 1 ∧ J * Jᴴ = Pmat q R σ) ∧
    ∀ J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ,
      Jᴴ * J = 1 → J * Jᴴ = Pmat q R σ →
        stinespring (isoTensor J (conjMat J)) (maxEnt (Fin (k ^ 2 * q * m * (N - 1) * ℓ))) =
          rhoKT k ((q : ℝ) / m) := by sorry

end SuperaddPerm
