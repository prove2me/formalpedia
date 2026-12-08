-- Prove2me | Theorems.hex_d2.hex_0a.Thm_CollectivityEntanglement_theorem_1
-- name    : CollectivityEntanglement.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:23:03.678485+00:00
-- url     : https://prove2.me/theorems/d20add32-8b76-5618-b394-4c6f35b09f90
-- title:
--   Theorem 1 — arbitrary-bipartition bound q_* ≤ C_mic f_α(n), S_A ≤ C_arb g_α(n) with explicit constants
-- statement:
--   Under the microscopic assumptions (fixed D ≥ 1, 0 ≤ α < D, d ≥ 2, J, µ0 ≥ 1, ḡ, ∆ > 0), there is n0 such that for every n ≥ n0, every Hamiltonian H on the box Λ (open or periodic) satisfying (S.6)-(S.8), (S.12), (S.13) and every bipartition A ⊆ Λ: q* ≤ C_mic·f_α(n) and S_A(|Ω⟩) ≤ C_arb·g_α(n), where f_α(n) = n^{−1}, log(en)/n, n^{−2β} and g_α(n) = log(en), (log(en))^2, n^{2α/D−1}log(en) for α < D/2, α = D/2, D/2 < α < D, with C_mic := 16d^4(J/∆)^2(ḡ/∆)Ξ_{D,α,µ0} and C_arb := [1 + log(d−1)]·max{1, C_mic}. In particular, C_arb = O_{D,α,d,µ0}(1 + (J/∆)^2 ḡ/∆): there is c > 0 depending only on D, α, d, µ0 with C_arb ≤ c(1 + (J/∆)^2 ḡ/∆) for all J ≥ 0, ḡ ≥ 0, ∆ > 0.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: for all sufficiently large n → ∃ n₀ quantified before the boundary condition, the side ℓ, the Hamiltonian and the cut, with the bound for every n = ℓ^D ≥ n₀; reason: the paper states that n₀ depends only on the fixed parameters (p. 3, PDF 18); same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}², q_* := max_i q_i, λ_* := (1 − q_*)^{1/2} → q_i := 1 − λ_max(ρ_i), q_* := ⨆_i q_i, λ_* := (1 − q_*)^{1/2}; reason: for the top-eigenvector reference vectors of (S.17) both expressions coincide; the maximum over the finite nonempty site set is the supremum
--   - encoding: C_arb = O_{D,α,d,µ0}(1 + (J/∆)^2 ḡ/∆) with an implicit factor independent of J, ḡ, ∆ → ∃ c > 0 (after D, α, d, µ0, before J, ḡ, ∆) with C_arb ≤ c(1 + (J/∆)^2 ḡ/∆) for all J ≥ 0, ḡ ≥ 0, ∆ > 0; reason: the O-statement with its stated dependence; ḡ = g0 + Jγ0 ≥ 0 always, so no instance is excluded
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Theorem 1, p. 25 (PDF 40)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Theorem 1 (Supplementary p. 25, PDF 40). Under the microscopic assumptions, for every
bipartition and all sufficiently large `n`: `q_* ≤ C_mic f_α(n)` and `S_A(|Ω⟩) ≤ C_arb g_α(n)`, with
`f_α(n) = n^{−1}, log(en)/n, n^{−2β}` and `g_α(n) = log(en), (log(en))², n^{2α/D−1} log(en)` for
`α < D/2`, `α = D/2`, `D/2 < α < D`, and the explicit constants
`C_mic := 16d⁴(J/∆)²(ḡ/∆)Ξ_{D,α,µ₀}`, `C_arb := [1 + log(d−1)] max{1, C_mic}`. The threshold `n₀`
depends only on the fixed parameters, not on `H`, the bipartition or the boundary condition. In
particular `C_arb = O_{D,α,d,µ₀}(1 + (J/∆)²ḡ/∆)`, with an implicit factor independent of `J`, `ḡ`, `∆`
(second conjunct). -/
theorem theorem_1 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D)
    (hd : 2 ≤ d) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) :
    (∃ n0 : ℕ, ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
        qStar Ω ≤ Cmic D d α J μ0 gbar Δ * fAlpha D α (nSites D ℓ) ∧
        ∀ A : Finset (Site D ℓ),
          entEntropy Ω A ≤ Carb D d α J μ0 gbar Δ * gAlpha D α (nSites D ℓ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ J' gbar' Δ' : ℝ, 0 ≤ J' → 0 ≤ gbar' → 0 < Δ' →
      Carb D d α J' μ0 gbar' Δ' ≤ c * (1 + (J' / Δ') ^ 2 * (gbar' / Δ')) := by sorry

end CollectivityEntanglement
