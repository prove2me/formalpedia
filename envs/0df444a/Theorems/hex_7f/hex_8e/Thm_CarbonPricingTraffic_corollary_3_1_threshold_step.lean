-- Prove2me | Theorems.hex_7f.hex_8e.Thm_CarbonPricingTraffic_corollary_3_1_threshold_step
-- name    : CarbonPricingTraffic.corollary_3_1_threshold_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:23.384266+00:00
-- url     : https://prove2.me/theorems/7f8ed4b6-6248-58d2-88e3-b6cbb4915629
-- title:
--   Corollary 3.1 (proof): above the threshold only minimum-externality paths are used
-- statement:
--   Consider a single externality class with constant externality factors, and fix a commodity $i$. Let all its path travel times lie in $[\underline\tau_i,\overline\tau_i]$. Let $g^*_i$ be the smallest externality factor of its paths and $g^\circ_i>g^*_i$ the second-smallest, so that every path $p$ has $g_{i,p}=g^*_i$ or $g_{i,p}\ge g^\circ_i$. If
--   $$
--   \lambda>\frac{\overline\tau_i-\underline\tau_i}{g^\circ_i-g^*_i},
--   $$
--   and a path $p$ satisfies the Wardrop inequality
--   $$
--   \tau_{i,p}+\lambda\,g_{i,p}\le\tau_{i,q}+\lambda\,g^*_i
--   $$
--   against a path $q$ with $g_{i,q}=g^*_i$, then $g_{i,p}=g^*_i$.
--
--   This is the threshold in Corollary 3.1. Above the price $\max_i(\overline\tau_i-\underline\tau_i)/(g^\circ_i-g^*_i)$, every Wardrop equilibrium uses only minimum-externality paths, and so respects the minimal feasible budget. The source obtains it by instantiating the bound $\alpha_0$ of (2) from the proof of Theorem 3.3 with the separating vector $\lambda=1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.1 and its proof, p. 13

import Mathlib

namespace CarbonPricingTraffic

/-- **Threshold step in the proof of Corollary 3.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 13). For one externality class with
constant factors, fix a commodity with travel times in `[τ_lo, τ_hi]`, smallest externality `g*`
and second-smallest externality `g° > g*` (so every path has `g_p = g*` or `g_p ≥ g°`). If
`λ > (τ_hi - τ_lo)/(g° - g*)` and a path `p` satisfies the equilibrium inequality
`τ_p + λ g_p ≤ τ_q + λ g*` against a path `q` of minimal externality, then `g_p = g*`. -/
theorem corollary_3_1_threshold_step (τlo τhi gs gc l τp τq gp : ℝ)
    (hτp : τp ∈ Set.Icc τlo τhi) (hτq : τq ∈ Set.Icc τlo τhi) (hgap : gs < gc)
    (hgp : gp = gs ∨ gc ≤ gp) (hl : (τhi - τlo) / (gc - gs) < l)
    (heq : τp + l * gp ≤ τq + l * gs) : gp = gs := by sorry

end CarbonPricingTraffic
