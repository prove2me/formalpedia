-- Prove2me | Theorems.hex_90.hex_76.Thm_GeneralQPA_lemma_S6_1
-- name    : GeneralQPA.lemma_S6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:31.76856+00:00
-- url     : https://prove2.me/theorems/90762182-38c8-5183-aff2-6ef90b456d16
-- title:
--   Lemma S6.1 — removing mass above the target row costs leading-order F-symbol weight
-- statement:
--   Let $\epsilon>0$, $[\bar\varsigma]\in R_\epsilon$, $R>0$, let $R^{[\mu]}$ be the overhang removal rates of Lemma S4.27, and let $\mathbf R$ be valid removal rates with $\sum_{i<k}R_i=\delta\ge0$ and $\sum_iR_i=\sum_iR^{[\mu]}_i=R$. Then
--
--   $$A_k([\bar\varsigma],R^{[\mu]})-A_k([\bar\varsigma],\mathbf R)\ge\frac18\min\Big(\delta,\frac{\epsilon R}{R+\epsilon}\Big)\Big(1+\frac1R\Big),$$
--
--   and for $1\le i\le k-1$, $A_i([\bar\varsigma],\mathbf R)\le2\delta\frac{R+\epsilon}{R\epsilon}$.
--
--   Differences from the source:
--   - reading: 'a removal-rate vector R' → valid removal rates (0 ≤ R_j ≤ ∆̄_{j,j+1}); reason: the proof uses Lemma S4.28 for valid rates
--   - reading: R (the total) implicitly positive → R > 0; reason: 1/R appears in the bound
--   - generalization: [ς̄] a normalized sector diagram in R_ϵ → any point x ∈ R_ϵ; reason: the statement is about real normalized vectors; sector diagrams are a special case
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S6.1, p. 67 (PDF 83)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S6.1 (Above-target deviations from overhang removal), PDF 83. Let `[ς̄] ∈ R_ϵ`,
`R > 0`, `R^{[µ]}` the overhang rates (Lemma S4.27) and `R` valid removal rates with
`Σ_{i<k} R_i = δ ≥ 0` and `Σ_i R_i = Σ_i R^{[µ]}_i = R`. Then
`A_k([ς̄], R^{[µ]}) − A_k([ς̄], R) ≥ (1/8) min(δ, ϵR/(R + ϵ)) (1 + 1/R)` (Eq. (S503)), and
`A_i([ς̄], R) ≤ 2δ (R + ϵ)/(Rϵ)` for `1 ≤ i ≤ k − 1` (Eq. (S504)). -/
theorem lemma_S6_1 {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) (k : Fin d)
    (x : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ) (R : ℝ) (hR : 0 < R) (Rv : Fin d → ℝ)
    (hRv : IsValidRates x Rv) (hsum : ∑ i, Rv i = R) :
    let δ : ℝ := ∑ i ∈ Finset.univ.filter (· < k), Rv i
    (1 / 8 : ℝ) * min δ (ϵ * R / (R + ϵ)) * (1 + 1 / R) ≤
        Acoef x (overhangRates x k R) k - Acoef x Rv k ∧
      ∀ i, i < k → Acoef x Rv i ≤ 2 * δ * (R + ϵ) / (R * ϵ) := by sorry

end GeneralQPA
