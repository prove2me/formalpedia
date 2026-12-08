-- Prove2me | Theorems.hex_a6.hex_1c.Thm_SuperaddPerm_theorem_4_8
-- name    : SuperaddPerm.theorem_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:11.245388+00:00
-- url     : https://prove2.me/theorems/a61cd133-c07d-5517-8cad-1c5a46842941
-- title:
--   Theorem 4.8 — deterministic permutations: the Theorem 4.7 guarantee for the class (169) gives $\sup_A|\lambda_{\max}\Gamma^\sigma_N(A)-h_{K_{k,t}}(A)|\le\delta$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. Apply Theorem 4.7 with $s=k^2m^2$, $r=r_0=k^2qm\ell$, $D=2$, $R=R_0=k^2m^2\sqrt\ell$ (169). For any tolerance $\delta>0$, every tuple $\sigma_N\in S_N^\Theta$ ($N\ge2$, indexed by $\Theta$) with the guarantee (168) of Theorem 4.7 — for every $1\le r'\le r_0$ and every self-adjoint reduced polynomial $p=\sum_{|w|\le2}B_w\otimes Z_w$ with $B_w\in M_{r'}$, $\max_w\|B_w\|_F\le R_0$: $d_H(\operatorname{spec}p(U_N),\operatorname{spec}p(L))\le\delta$ — satisfies
--
--   $$\sup_{A=A^*\in M_k,\ \|A\|\le1}\big|\lambda_{\max}(\Gamma^\sigma_N(A))-h_{K_{k,t}}(A)\big|\le\delta.\qquad(170)$$
--
--   In particular $\mathrm{err}_N(\sigma_N)\le\delta$.
--
--   Differences from the source:
--   - generalization: 'the resulting tuple' of the O'Donnell–Wu algorithm (Theorem 4.7) with the parameters (169) → every tuple σ with SpectralApprox r₀ 2 R₀ δ σ, i.e. the guarantee (168) for the class (167) with the parameters (169); reason: the O'Donnell–Wu output has exactly this guarantee (Theorem 4.7, quoted), so the Lean statement specializes to the paper's; Theorem 4.7 is not assumed
--   - encoding: F_s with generators 1, …, s; the tuple 'indexed by Θ in a fixed order' → F_Θ and tuples indexed by Θ; reason: a bijection Θ ≃ {1, …, s} identifies the two; spectra are unchanged
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 4.8, p. 24

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Theorem 4.8 (Deterministic permutations), arXiv:2608.25961v2, pp. 24-25. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity. Take the
parameters (169) of Theorem 4.7: `s = k²m²`, `r = r₀ = k²qmℓ`, `D = 2`, `R = R₀ = k²m²√ℓ`. For any
tolerance `δ > 0`, every tuple `σ_N ∈ S_N^Θ` (`N ≥ 2`) with the guarantee (168) of Theorem 4.7 for
this class (for every `1 ≤ r' ≤ r₀` and every self-adjoint reduced polynomial
`p = ∑_{|w| ≤ 2} B_w ⊗ Z_w`, `B_w ∈ M_{r'}`, `max_w ‖B_w‖_F ≤ R₀`:
`d_H(spec p(U_N), spec p(L)) ≤ δ`) satisfies
`sup_{A = A*, ‖A‖ ≤ 1} |λ_max(Γ^σ_N(A)) − h_{K_{k,t}}(A)| ≤ δ` (170); in particular
`err_N(σ_N) ≤ δ`. -/
theorem theorem_4_8 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N))
    (hσ : SpectralApprox (k ^ 2 * q * m * ℓ) 2 (((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ) δ σ) :
    supErrN q R σ ≤ δ ∧ errN q R σ ≤ δ := by sorry

end SuperaddPerm
