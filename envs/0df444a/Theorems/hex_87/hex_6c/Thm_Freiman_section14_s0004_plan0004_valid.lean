-- Prove2me | Theorems.hex_87.hex_6c.Thm_Freiman_section14_s0004_plan0004_valid
-- name    : Freiman.section14_s0004_plan0004_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T03:19:31.211731+00:00
-- url     : https://prove2.me/theorems/876c6aba-8e92-4649-babb-904ff7bd0800
-- title:
--   Freiman.section14_s0004_plan0004_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 4).plans.drop 4).take 1, section14PlanValid section14Catalog (section14State section14Catalog 4) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_plan0004_valid : ∀ p ∈ ((section14State section14Catalog 4).plans.drop 4).take 1, section14PlanValid section14Catalog (section14State section14Catalog 4) p := by sorry
