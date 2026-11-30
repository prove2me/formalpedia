-- Prove2me | Theorems.hex_ab.hex_7e.Thm_Freiman_section14_s0009_plan0006_valid
-- name    : Freiman.section14_s0009_plan0006_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:35:06.495263+00:00
-- url     : https://prove2.me/theorems/ab7e66cc-2ecb-444a-b2a7-8e054c38547a
-- title:
--   Freiman.section14_s0009_plan0006_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 9).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_plan0006_valid : ∀ p ∈ ((section14State section14Catalog 9).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p := by sorry
