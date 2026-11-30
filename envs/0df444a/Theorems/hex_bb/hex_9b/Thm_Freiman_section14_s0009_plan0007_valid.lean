-- Prove2me | Theorems.hex_bb.hex_9b.Thm_Freiman_section14_s0009_plan0007_valid
-- name    : Freiman.section14_s0009_plan0007_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:36:39.676406+00:00
-- url     : https://prove2.me/theorems/bb9b38a1-3401-41b2-b42e-142d13f14d0b
-- title:
--   Freiman.section14_s0009_plan0007_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 9).plans.drop 7).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_plan0007_valid : ∀ p ∈ ((section14State section14Catalog 9).plans.drop 7).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p := by sorry
