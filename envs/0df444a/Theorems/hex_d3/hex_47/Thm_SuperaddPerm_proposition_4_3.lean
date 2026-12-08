-- Prove2me | Theorems.hex_d3.hex_47.Thm_SuperaddPerm_proposition_4_3
-- name    : SuperaddPerm.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:53.565486+00:00
-- url     : https://prove2.me/theorems/d347d55d-7a7a-5472-a05d-2406f0a545ce
-- title:
--   Proposition 4.3 — small one-sided error implies nonadditivity: $H_{\min}(\Phi^\sigma_N)\ge H^*(k,t)-\Omega_k(\varepsilon/2)$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. If $\mathrm{err}_N(\sigma_N)\le\varepsilon$ and $0\le\varepsilon/2\le1-1/k$, then
--
--   $$H_{\min}(\Phi^\sigma_N)\ge H^*(k,t)-\Omega_k(\varepsilon/2).\qquad(159)$$
--
--   In particular, if $2\Omega_k(\varepsilon/2)<\Delta_{k,t}$ (160), then $H_{\min}(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)<2H_{\min}(\Phi^\sigma_N)$ (161). Here $N\ge2$ and $\sigma_N$ is any permutation tuple.
--
--   Differences from the source:
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
--   - encoding: log (natural, Section 4.4 numerics) → Real.log / Real.negMulLog; reason: the paper's numerics (H_Bell = 9.5767, 8(1 + log s) < 151) are in nats; same values
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Proposition 4.3, p. 23

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Proposition 4.3 (Small one-sided error implies nonadditivity), arXiv:2608.25961v2, p. 23.
Let `k, m ≥ 2`, `1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace
identity. If `err_N(σ_N) ≤ ε` and `0 ≤ ε/2 ≤ 1 − 1/k`, then
`Hmin(Φ^σ_N) ≥ H*(k,t) − Ω_k(ε/2)` (159); if moreover `2Ω_k(ε/2) < Δ_{k,t}` (160), then
`Hmin(Φ^σ_N ⊗ Φ̄^σ_N) < 2 Hmin(Φ^σ_N)` (161). -/
theorem proposition_4_3 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N)) (ε : ℝ)
    (herr : errN q R σ ≤ ε) (hε₀ : 0 ≤ ε / 2) (hε₁ : ε / 2 ≤ 1 - 1 / (k : ℝ)) :
    Hstar k ((q : ℝ) / m) - OmegaK k (ε / 2) ≤ hminN q R σ ∧
    (2 * OmegaK k (ε / 2) < Delta k ((q : ℝ) / m) →
      hminPairN q R σ < 2 * hminN q R σ) := by sorry

end SuperaddPerm
