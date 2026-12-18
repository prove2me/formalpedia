-- Prove2me | Theorems.hex_74.hex_7c.Thm_SuperaddPerm_lemma_3_3
-- name    : SuperaddPerm.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:22.929489+00:00
-- url     : https://prove2.me/theorems/747ccabf-1d3a-5a57-b241-f89e5300e0a6
-- title:
--   Lemma 3.3 — exact compressed moment $\varphi_N(\pi_{k,N}(A_1)P\pi_{k,N}(A_2)P)=t^2\mathrm{tr}_k(A_1A_2)+t(1-t)\mathrm{tr}_kA_1\mathrm{tr}_kA_2$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. For every $N\ge2$, every permutation tuple $\sigma_N$ and all $A_1,A_2\in M_k$,
--
--   $$\varphi_N(\pi_{k,N}(A_1)P^\sigma_N\pi_{k,N}(A_2)P^\sigma_N)=t^2\operatorname{tr}_k(A_1A_2)+t(1-t)\operatorname{tr}_k(A_1)\operatorname{tr}_k(A_2)\qquad(119)$$
--
--   and $\tau^\sigma_N(\Gamma^\sigma_N(A_1)\Gamma^\sigma_N(A_2))=t\operatorname{tr}_k(A_1A_2)+(1-t)\operatorname{tr}_k(A_1)\operatorname{tr}_k(A_2)$ (120).
--
--   Differences from the source:
--   - generalization: the clock family (88) of Section 3.1 → any unitary family R satisfying the rectangle trace identity (115); reason: the proof uses only (116) (via (124)); the clock family is an instance by Lemma 3.2, and Section 4.4 needs the family (185)
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
--   - encoding: φ_N the normalized trace of B(H^fin_N); τ^σ_N = Tr/r_N → Tr(X)/(k²m²(N−1)ℓ) and Tr(X)/(k²qm(N−1)ℓ) of the encoded operators; reason: the operators involved vanish off H^fin_N, so the traces agree
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Lemma 3.3, p. 19

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Lemma 3.3 (Exact compressed moment), arXiv:2608.25961v2, p. 19. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ)_{ξ ∈ Θ} ⊆ U(ℓ)` satisfy the rectangle trace identity. For
every `N ≥ 2`, every permutation tuple `σ_N` and all `A₁, A₂ ∈ M_k`,
`φ_N(π_{k,N}(A₁) P^σ_N π_{k,N}(A₂) P^σ_N) = t² tr_k(A₁A₂) + t(1 − t) tr_k(A₁) tr_k(A₂)` (119) and
`τ^σ_N(Γ^σ_N(A₁) Γ^σ_N(A₂)) = t tr_k(A₁A₂) + (1 − t) tr_k(A₁) tr_k(A₂)` (120). -/
theorem lemma_3_3 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N))
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    phiN k m N ℓ (piK N ℓ m A₁ * Pmat q R σ * piK N ℓ m A₂ * Pmat q R σ) =
        ((q : ℂ) / m) ^ 2 * ntr (A₁ * A₂) + ((q : ℂ) / m) * (1 - (q : ℂ) / m) * ntr A₁ * ntr A₂ ∧
    tauN k m N ℓ q (GammaN q R σ A₁ * GammaN q R σ A₂) =
        ((q : ℂ) / m) * ntr (A₁ * A₂) + (1 - (q : ℂ) / m) * ntr A₁ * ntr A₂ := by sorry

end SuperaddPerm
