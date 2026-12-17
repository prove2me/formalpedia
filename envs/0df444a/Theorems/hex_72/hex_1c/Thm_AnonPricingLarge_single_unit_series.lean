-- Prove2me | Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
-- name    : AnonPricingLarge.single_unit_series
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:26:32.210695+00:00
-- url     : https://prove2.me/theorems/721c4586-6331-5854-acbd-c0456fa5e325
-- title:
--   Single-unit extremal distribution and revenue series
-- statement:
--   For a price $x>1$, let $D_1^*,R_1^*,Q_1^*$ be the three functions defined by the limiting Poisson equation for one unit. Then
--   $$D_1^*(x)=1-1/x,\qquad R_1^*(x)=-x\log(1-1/x),$$
--   and their revenue and quantile series converge to the respective values:
--   $$R_1^*(x)=\sum_{t\ge1}\frac{x^{1-t}}t,\qquad Q_1^*(x)=\sum_{t\ge1}\frac{t-1}{t^2}x^{-t}.$$
--
--   These identities determine the integrand in the single-unit revenue formula.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.4, case k=1, p. 17, formulas following equation (14).

import Definitions.hex_f6.hex_30.Def_AnonPricingLarge_DStar
import Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
import Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar
open AnonPricingLarge
open scoped ENNReal

theorem AnonPricingLarge.single_unit_series (x : ℝ) (hx : 1 < x) :
    DStar 1 x = 1 - 1 / x ∧ RStar 1 x = -x * Real.log (1 - 1 / x) ∧
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1) * x ^ (-(s : ℤ))) (RStar 1 x) ∧
    HasSum (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1) ^ 2 * x ^ (-((s : ℤ) + 1))) (QStar 1 x) := by sorry
