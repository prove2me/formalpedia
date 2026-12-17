-- Prove2me | Theorems.hex_83.hex_f9.Thm_SwitchbackFLD_two_price_fixed_gap_limits
-- name    : SwitchbackFLD.two_price_fixed_gap_limits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:50:52.679455+00:00
-- url     : https://prove2.me/theorems/83f915da-1622-5643-9bdd-85440de4268e
-- title:
--   Fixed-gap limits for the two naive switchback estimators
-- statement:
--   Fix the homogeneous-patience setting of Theorems 1 and 2. For a positive price gap $e<p^*$, set $x=p^*+q\gamma e/(1-\gamma)$ and $l=p^*-e$. Both estimators are integrable for sufficiently small positive ending probability $\delta$, and
--   $$
--   \lim_{\delta\downarrow 0}\mathbb E[\hat d_C]=\frac{D(x)-D(l)}{qe},\qquad
--   \lim_{\delta\downarrow 0}\mathbb E[\hat d_N]=\frac{D(x)-D(l)}{e}.
--   $$
--
--   These identities isolate the long-horizon purchase and sales accounting at fixed experimental prices. Their dependence on the gap determines both first-order bias factors.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2 pp. 36–37, Eq. (34) and subsequent fixed-gap identities, and Theorem 2 p. 17.

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open Filter Topology SwitchbackFLD

theorem SwitchbackFLD.two_price_fixed_gap_limits (V pstar q γ : ℝ) (hp : 0 < pstar) (hq : 0 < q ∧ q < 1) (P : Population)
    (hP : IsModel V P) (hγ : ∀ ω, P.pat ω = γ) (hA1 : ∃ Γ, Assumption1 Γ P)
    (hA2 : Assumption2 P) (hA3 : ∃ ϵ0 d0 ρ : ℝ, 0 < ϵ0 ∧ Assumption3 pstar ϵ0 d0 ρ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ twoS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (twoS pstar ϵ) (twoQ q) δ P) :
    ∀ ϵ : ℝ, 0 < ϵ → ϵ < pstar →
      let L := (avgDemand P (pstar + (γ / (1 - γ) * q) * ϵ) - avgDemand P (pstar - ϵ)) / ϵ
      ((∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveTotal pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveTotal pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 (L / q))) ∧
      ((∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 L)) := by sorry
