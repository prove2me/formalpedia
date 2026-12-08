-- Prove2me | Theorems.hex_82.hex_bb.Thm_SuperaddPerm_corollary_4_6
-- name    : SuperaddPerm.corollary_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:08.040201+00:00
-- url     : https://prove2.me/theorems/82bbb3d9-0288-59ba-8759-b5f6bb068ecf
-- title:
--   Corollary 4.6 — random permutation counterexamples: $\Pr\{H_{\min}(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)<2H_{\min}(\Phi^\sigma_N)\}\to1$ when $\Delta_{k,t}>0$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. If $\Delta_{k,t}>0$, then independent uniform permutations satisfy
--
--   $$\Pr\{H_{\min}(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)<2H_{\min}(\Phi^\sigma_N)\}\longrightarrow1\qquad(N\to\infty).\qquad(165)$$
--
--   Differences from the source:
--   - encoding: independent uniform permutations σ_{ξ,N} of [N] → the uniform (normalized counting) measure on Θ → S_N, StrongConv.uniformProb; reason: the joint law of independent uniform permutations is the uniform law on S_N^Θ; same probabilities
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Corollary 4.6, p. 24

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly

set_option autoImplicit false

namespace SuperaddPerm

open Matrix Filter Topology

/-- Corollary 4.6 (Random permutation counterexamples), arXiv:2608.25961v2, p. 24. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity. If
`Δ_{k,t} > 0`, then independent uniform permutations satisfy
`Pr{Hmin(Φ^σ_N ⊗ Φ̄^σ_N) < 2 Hmin(Φ^σ_N)} → 1` (165). -/
theorem corollary_4_6 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (hΔ : 0 < Delta k ((q : ℝ) / m)) :
    Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => Nonadditive q R σ))
      atTop (𝓝 1) := by sorry

end SuperaddPerm
