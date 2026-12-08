-- Prove2me | Theorems.hex_6d.hex_15.Thm_CollectivityEntanglement_theorem_2
-- name    : CollectivityEntanglement.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:33.918147+00:00
-- url     : https://prove2.me/theorems/6d151e30-665a-546c-ac19-1d457231a4e5
-- title:
--   Theorem 2 — polylogarithmic regular-cut bound S_A ≤ C_ent[log(en)]^a with explicit constants
-- statement:
--   Under the microscopic assumptions and a regular exact hierarchy (S.490), let the cut satisfy (S.557) with 0 ≤ θ < 2β, D/2 < α < (D+1)/2, 0 < ν < min{β, 4β^2, (2β−θ)/(1−θ)}, p ≥ 3, z, C_ind, K from (S.489), (S.535), (S.537). Then for all sufficiently large n, S_A(|Ω⟩) ≤ C_ent[log(en)]^a with C_ent := (C_ν+1)[C_ν + 1 + 2(1 + C_ν^3)(2zC_ind + 1)(1 + 9C_AC_ind/(C_ind − 1))] and a := K + 2 + C_ν log(2zC_ind^2). In particular this holds for codimension-one regular cuts with θ = (D−1)/D. With p := 3, ν := ½ min{β, 4β^2, (2β−θ)/(1−θ)}, C_ent = O_{D,α,d,µ0,θ}((1+C_A)G) and a = O_{D,α,d,µ0,θ}(1 + log G), G := 1 + ḡ/∆ + µ0J/∆ + (J/∆)^2ḡ/∆ + (µ0J/∆)^2 max{1, ḡ/∆, µ0J/∆}.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: for all sufficiently large n → ∃ n₀ quantified before the boundary condition, the side ℓ, the Hamiltonian and the cut, with the bound for every n = ℓ^D ≥ n₀; reason: the paper states that n₀ depends only on the fixed parameters (p. 3, PDF 18); same instances
--   - reading: "a regular exact hierarchy" and the cut condition (S.557) for that hierarchy → for every Skeleton with exact tilings and (S.490) (c_b > 0 fixed), constant cutoff z, stopped at the first s with n^{(s)} ≤ log(en)^K, and every A with |C_s(A)| ≤ C_A[n^{(s)}]^θ (1 ≤ s ≤ s_fin); reason: the cut condition refers only to the tilings; the paper’s n₀ depends on the fixed parameters, ν, p, c_b, θ, C_A, quantified before the hierarchy
--   - encoding: "C_ent = O_{D,α,d,µ₀,θ}((1+C_A)G), a = O(1 + log G)" → second conjunct: ∃ c > 0 depending only on D, α, d, µ₀, θ such that for all J ≥ 0, ḡ ≥ 0, ∆ > 0, C_A ≥ 0 (with p = 3, ν = ½min{β, 4β², (2β−θ)/(1−θ)}) C_ent ≤ c(1+C_A)G and a ≤ c(1 + log G); reason: same content
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Theorem 2, p. 66 (PDF 81)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Theorem 2 (Supplementary p. 66, PDF 81). Under the microscopic assumptions and a regular exact
hierarchy (S.490), let the cut satisfy Eq. (S.557), `|C_s(A)| ≤ C_A[n^{(s)}]^θ` for `1 ≤ s ≤ s_fin`,
with `0 ≤ θ < 2β`. Suppose `D/2 < α < (D+1)/2` and `0 < ν < min{β, 4β², (2β−θ)/(1−θ)}`; fix `p ≥ 3`
and take `z, C_ind, K` from Eqs. (S.489), (S.535), (S.537). Then for all sufficiently large `n`,
`S_A(|Ω⟩) ≤ C_ent[log(en)]^a` with
`C_ent := (C_ν+1)[C_ν + 1 + 2(1 + C_ν³)(2zC_ind + 1)(1 + 9C_AC_ind/(C_ind − 1))]` and
`a := K + 2 + C_ν log(2zC_ind²)`, independent of `n` and of the cut apart from `C_A` (in particular
for codimension-one regular cuts with `θ = (D−1)/D`). With `p := 3`,
`ν := ½ min{β, 4β², (2β−θ)/(1−θ)}`: `C_ent = O_{D,α,d,µ₀,θ}((1 + C_A)G)` and
`a = O_{D,α,d,µ₀,θ}(1 + log G)`, `G := 1 + ḡ/∆ + µ₀J/∆ + (J/∆)²ḡ/∆ + (µ₀J/∆)² max{1, ḡ/∆, µ₀J/∆}`,
with implicit factors independent of `J, ḡ, ∆, C_A, n`. -/
theorem theorem_2 :
    (∀ (D d : ℕ) (α J μ0 gbar Δ θ ν p cb CA : ℝ), 1 ≤ D → (D : ℝ) / 2 < α → α < (D + 1) / 2 →
      2 ≤ d → 0 ≤ J → 1 ≤ μ0 → 0 < Δ → 0 ≤ θ → θ < 2 * beta D α → 0 < ν → ν < beta D α →
      ν < 4 * beta D α ^ 2 → ν < (2 * beta D α - θ) / (1 - θ) → 3 ≤ p → 0 < cb → 0 ≤ CA →
      let z := zInd D α ν p
      let Ci := Cind D d α J μ0 gbar Δ z
      let K := Kstop D d α J μ0 gbar Δ ν z
      ∃ n0 : ℕ, ∀ (bc : BC) (ℓΛ : ℕ), n0 ≤ nSites D ℓΛ →
        ∀ (h : TwoLocal (microDims D ℓΛ d)) (Ω : Vec (microDims D ℓΛ d)) (E : ℝ),
          MicroAssump bc α J μ0 gbar Δ h Ω E →
        ∀ S : Skeleton D ℓΛ, S.IsRegular ν cb z → S.StopsAt (logen (nSites D ℓΛ) ^ K) →
        ∀ A : Finset (Site D ℓΛ), S.CutCond A CA θ →
          entEntropy Ω A ≤ Cent (Cnu ν) Ci CA z * logen (nSites D ℓΛ) ^ aExp (Cnu ν) Ci K z) ∧
    (∀ (D d : ℕ) (α μ0 θ : ℝ), 1 ≤ D → (D : ℝ) / 2 < α → α < (D + 1) / 2 → 2 ≤ d → 1 ≤ μ0 →
      0 ≤ θ → θ < 2 * beta D α →
      ∃ c : ℝ, 0 < c ∧ ∀ (J gbar Δ CA : ℝ), 0 ≤ J → 0 ≤ gbar → 0 < Δ → 0 ≤ CA →
        let ν := (1 / 2) * min (beta D α) (min (4 * beta D α ^ 2) ((2 * beta D α - θ) / (1 - θ)))
        let z := zInd D α ν 3
        let Ci := Cind D d α J μ0 gbar Δ z
        let K := Kstop D d α J μ0 gbar Δ ν z
        Cent (Cnu ν) Ci CA z ≤ c * ((1 + CA) * Gsum J μ0 gbar Δ) ∧
        aExp (Cnu ν) Ci K z ≤ c * (1 + Real.log (Gsum J μ0 gbar Δ))) := by sorry

end CollectivityEntanglement
