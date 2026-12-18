-- Prove2me | Theorems.hex_d3.hex_48.Thm_AnonPricingLarge_limiting_revenue_comparison
-- name    : AnonPricingLarge.limiting_revenue_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:23.821794+00:00
-- url     : https://prove2.me/theorems/d3488dde-90aa-57e5-95e8-8738346df045
-- title:
--   Single-unit comparison for the limiting optimal revenue
-- statement:
--   Write $\rho(k)$ for the limiting worst-case optimal-to-anonymous revenue ratio at supply $k$. At every positive integer supply,
--   $$\rho(k)\le\rho(1),\qquad \rho(1)=2+\int_1^\infty(1-e^{-Q_1^*(x)})\,dx.$$
--
--   This identifies the economic ratio with the single-unit integral and locates the supply attaining the largest ratio.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.4, equation (14), pp. 17–18, and the single-unit revenue identity on p. 17.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
open AnonPricingLarge
open scoped ENNReal

theorem AnonPricingLarge.limiting_revenue_comparison : (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧ rho 1 = ENNReal.ofReal V1 := by sorry
