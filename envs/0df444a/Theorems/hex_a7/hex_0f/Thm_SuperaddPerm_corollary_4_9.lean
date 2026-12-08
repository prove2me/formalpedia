-- Prove2me | Theorems.hex_a7.hex_0f.Thm_SuperaddPerm_corollary_4_9
-- name    : SuperaddPerm.corollary_4_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:59.170479+00:00
-- url     : https://prove2.me/theorems/a70f0d3a-0297-5223-8394-c18e601f71ef
-- title:
--   Corollary 4.9 — polynomial-time deterministic counterexamples (corrected: adds $\delta_0/2\le1-1/k$)
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. Assume $\Delta_{k,t}>0$ and choose $\delta_0>0$ with $\delta_0/2\le1-1/k$ and $2\Omega_k(\delta_0/2)<\Delta_{k,t}$. Then:
--
--   (a) every tuple $\sigma_N$ ($N\ge2$) with the spectral guarantee (168) of Theorem 4.7 for the parameters (169) ($r=r_0=k^2qm\ell$, $D=2$, $R=R_0=k^2m^2\sqrt\ell$) and tolerance $\delta_0$ satisfies $H_{\min}(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)<2H_{\min}(\Phi^\sigma_N)$ (171);
--
--   (b) there is a deterministic algorithm running in time polynomial in its input $M$ that outputs $N_M\ge M$ with $N_M/M\to1$ and a tuple $\sigma_M\in S_{N_M}^\Theta$ satisfying (171) for every sufficiently large $M$.
--
--   Differences from the source:
--   - correction: hypotheses Δ_{k,t} > 0, δ₀ > 0, 2Ω_k(δ₀/2) < Δ_{k,t} → additionally δ₀/2 ≤ 1 − 1/k; reason: the proof combines Theorem 4.8 with Proposition 4.3 at tolerance δ₀, and Proposition 4.3 requires 0 ≤ ε/2 ≤ 1 − 1/k (the Fannes–Audenaert range); excluded cases: δ₀ > 2(1 − 1/k), where for δ₀ ≥ 2 every tuple has err_N ≤ δ₀ and the printed claim would make every permutation channel nonadditive, which the paper never proves
--   - generalization: the O'Donnell–Wu output tuple run with the parameters (169) and tolerance δ₀ → (a): every tuple satisfying the guarantee (168) of Theorem 4.7 for the class (169) at tolerance δ₀; reason: Theorem 4.7 (quoted, [OW20]) gives exactly this guarantee for its output, so the Lean statement specializes to the paper's
--   - reading: the O'Donnell–Wu algorithm produces, in time polynomial in M, a channel satisfying (171) for every sufficiently large input M → (b): some f computed by a Turing machine in time polynomial in the unary input M, with outputs N_M ≥ M, N_M/M → 1 and tables of σ_M satisfying (171) eventually; reason: the algorithm is defined only in [OW20]; its size guarantee is (166), M ≤ N ≤ M + o(M)
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Corollary 4.9, p. 25

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly
import Definitions.hex_5b.hex_95.Def_SuperaddPerm_Algorithm

set_option autoImplicit false

namespace SuperaddPerm

open Matrix Filter Topology

/-- Corollary 4.9 (Polynomial-time deterministic counterexamples), arXiv:2608.25961v2, p. 25
(corrected: adds `δ₀/2 ≤ 1 − 1/k`). Let `k, m ≥ 2`, `1 ≤ q < m`, `t = q/m`, let `(R_ξ) ⊆ U(ℓ)`
satisfy the rectangle trace identity, assume `Δ_{k,t} > 0`, and choose `δ₀ > 0` with
`δ₀/2 ≤ 1 − 1/k` and `2Ω_k(δ₀/2) < Δ_{k,t}`. Then (a) every tuple `σ_N` (`N ≥ 2`) with the
spectral guarantee (168) of Theorem 4.7 for the parameters (169) and tolerance `δ₀` satisfies
`Hmin(Φ^σ_N ⊗ Φ̄^σ_N) < 2 Hmin(Φ^σ_N)` (171); and (b) a deterministic algorithm running in time
polynomial in its input `M` outputs `N_M ≥ M` with `N_M / M → 1` and a tuple
`σ_M ∈ S_{N_M}^Θ` such that (171) holds for every sufficiently large `M`. -/
theorem corollary_4_9 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (hΔ : 0 < Delta k ((q : ℝ) / m)) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : δ₀ / 2 ≤ 1 - 1 / (k : ℝ)) (hΩ : 2 * OmegaK k (δ₀ / 2) < Delta k ((q : ℝ) / m)) :
    (∀ (N : ℕ), 2 ≤ N → ∀ σ : Theta k m → Equiv.Perm (Fin N),
      SpectralApprox (k ^ 2 * q * m * ℓ) 2 (((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ) δ₀ σ →
        Nonadditive q R σ) ∧
    (∃ f : ℕ → ℕ × List (List ℕ), IsPolyTimeAlgorithm f ∧
      ∃ σ : ∀ M : ℕ, Theta k m → Equiv.Perm (Fin (f M).1),
        (∀ M, (f M).2 = permTables (σ M)) ∧ (∀ M, M ≤ (f M).1) ∧
        Tendsto (fun M : ℕ => ((f M).1 : ℝ) / M) atTop (𝓝 1) ∧
        ∀ᶠ M in atTop, Nonadditive q R (σ M)) := by sorry

end SuperaddPerm
