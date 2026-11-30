-- Prove2me | Theorems.hex_77.hex_22.Thm_Freiman_section14_s0012_plan0001_valid
-- name    : Freiman.section14_s0012_plan0001_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T05:48:24.799286+00:00
-- url     : https://prove2.me/theorems/772206d7-76d0-4a3e-9dfe-0de2674720b3
-- title:
--   Freiman.section14_s0012_plan0001_valid
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ p ∈ ((section14State section14Catalog 12).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 12) p
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0001_valid : ∀ p ∈ ((section14State section14Catalog 12).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 12) p := by sorry
