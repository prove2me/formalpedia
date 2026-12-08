-- Prove2me | Theorems.hex_bc.hex_4a.Thm_SuperaddPerm_proposition_4_12
-- name    : SuperaddPerm.proposition_4_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:52.817685+00:00
-- url     : https://prove2.me/theorems/bc4a93e5-5213-53cc-a1c6-aa6ed51191ff
-- title:
--   Proposition 4.12 — an explicit sufficient size: some tuple has $\mathrm{err}_N\le2\eta+\beta$, equivalently $d_{\to,T}(O^\sigma_N,K_{k,t})\le\eta+\beta/2$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity, and put $s=k^2m^2$, $r_0=k^2qm\ell$, $d_0=k^2-1$, $\vartheta_d=d(\log d+\log\log d+5)$. Let $\eta,\beta>0$. If
--
--   $$N>\frac{\pi r_0}3\vartheta_{d_0}\Big(1+\frac1\eta\Big)^{d_0}\big(8(1+\log s)\big)^8\Big(\frac{300(1+\eta)}\beta\Big)^9,\qquad(179)$$
--
--   then there exists a tuple $\sigma_N\in S_N^\Theta$ with $\mathrm{err}_N(\sigma_N)\le2\eta+\beta$ (180); equivalently $d_{\to,T}(O^\sigma_N,K_{k,t})\le\eta+\beta/2$ (181).
--
--   Differences from the source:
--   - encoding: 'Equivalently, d_{→,T}(O^σ_N, K_{k,t}) ≤ η + β/2' → both inequalities asserted for the same tuple; reason: the two forms are equivalent by (157); stating both keeps each form
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
--   - encoding: log (natural, Section 4.4 numerics) → Real.log / Real.negMulLog; reason: the paper's numerics (H_Bell = 9.5767, 8(1 + log s) < 151) are in nats; same values
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Proposition 4.12, p. 26

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Proposition 4.12 (An explicit sufficient size), arXiv:2608.25961v2, pp. 26-27. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity, and put
`s = k²m²`, `r₀ = k²qmℓ`, `d₀ = k² − 1`. Let `η, β > 0`. If
`N > (πr₀/3) ϑ_{d₀} (1 + 1/η)^{d₀} (8(1 + log s))^8 (300(1 + η)/β)^9` (179), then there is a tuple
`σ_N ∈ S_N^Θ` with `err_N(σ_N) ≤ 2η + β` (180), equivalently `d_{→,T}(O^σ_N, K_{k,t}) ≤ η + β/2`
(181). -/
theorem proposition_4_12 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) (N : ℕ)
    (hN : Real.pi * ((k ^ 2 * q * m * ℓ : ℕ) : ℝ) / 3 * vartheta (k ^ 2 - 1) *
        (1 + 1 / η) ^ (k ^ 2 - 1) * (8 * (1 + Real.log ((k ^ 2 * m ^ 2 : ℕ) : ℝ))) ^ 8 *
        (300 * (1 + η) / β) ^ 9 < N) :
    ∃ σ : Theta k m → Equiv.Perm (Fin N),
      errN q R σ ≤ 2 * η + β ∧
      dirTraceDist (outputBodyN q R σ) (Kbody k ((q : ℝ) / m)) ≤ η + β / 2 := by sorry

end SuperaddPerm
