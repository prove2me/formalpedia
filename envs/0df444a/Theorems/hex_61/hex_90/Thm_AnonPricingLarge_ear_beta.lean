-- Prove2me | Theorems.hex_61.hex_90.Thm_AnonPricingLarge_ear_beta
-- name    : AnonPricingLarge.ear_beta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:48:46.830566+00:00
-- url     : https://prove2.me/theorems/6190b7de-0071-527c-8bc9-4bcd92202ea5
-- title:
--   The ex ante benchmark is at most twice the threshold revenue
-- statement:
--   For positive integer supply $k$, the benchmark defined by the inverse truncated Poisson mean satisfies
--   $$\mathrm{EAR}^*_k=R^*_k(\alpha_k)\le 2k\beta_k.$$
--   Here $\alpha_k$ is the infimum of prices above $1/k$ where the cumulative quantile falls below or reaches $k$, and $\beta_k$ is the price with Poisson intensity $k$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.3, equation (11), p. 16.

import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar
open AnonPricingLarge

theorem AnonPricingLarge.ear_beta (k : ℕ) (hk : 1 ≤ k) : earStar k ≤ 2 * (k:ℝ) * betaStar k := by sorry
