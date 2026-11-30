-- Prove2me | Theorems.hex_b5.hex_a5.Thm_Freiman_section14_s0011_plan0002_valid
-- name    : Freiman.section14_s0011_plan0002_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T16:11:03.100141+00:00
-- url     : https://prove2.me/theorems/b5a5474a-08bf-44a5-9610-683cf3d4f5dc
-- title:
--   Freiman.section14_s0011_plan0002_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 11).plans.drop 2).take 1, section14PlanValid section14Catalog (section14State section14Catalog 11) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0002_valid : ∀ p ∈ ((section14State section14Catalog 11).plans.drop 2).take 1, section14PlanValid section14Catalog (section14State section14Catalog 11) p := by sorry
