-- Prove2me | Theorems.hex_6a.hex_76.Thm_AnonPricingLarge_multi_unit_bound
-- name    : AnonPricingLarge.multi_unit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:50.451009+00:00
-- url     : https://prove2.me/theorems/6a76c507-2ac0-5370-b165-50c3a78714d3
-- title:
--   A uniform separation for supplies of at least two units
-- statement:
--   For every integer supply $k\ge2$ the large-market limiting revenue ratio satisfies
--   $$\rho(k)\le 2.47.$$
--   Together with the single-unit evaluation, this places the maximum at one unit.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.4, pp. 17–18, cases k = 2, k = 3,4, and k ≥ 5.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
import Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar
open AnonPricingLarge MeasureTheory Set
open scoped ENNReal

theorem AnonPricingLarge.multi_unit_bound (k : ℕ) (hk : 2 ≤ k) : rho k ≤ ENNReal.ofReal 2.47 := by sorry
