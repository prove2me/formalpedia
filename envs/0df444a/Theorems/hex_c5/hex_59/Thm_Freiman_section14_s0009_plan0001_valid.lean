-- Prove2me | Theorems.hex_c5.hex_59.Thm_Freiman_section14_s0009_plan0001_valid
-- name    : Freiman.section14_s0009_plan0001_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:21:42.920022+00:00
-- url     : https://prove2.me/theorems/c5592291-eb81-40ee-b25b-98fafceb089b
-- title:
--   Freiman.section14_s0009_plan0001_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 9).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_plan0001_valid : ∀ p ∈ ((section14State section14Catalog 9).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p := by sorry
