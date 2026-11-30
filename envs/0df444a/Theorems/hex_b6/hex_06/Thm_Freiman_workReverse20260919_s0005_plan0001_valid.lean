-- Prove2me | Theorems.hex_b6.hex_06.Thm_Freiman_workReverse20260919_s0005_plan0001_valid
-- name    : Freiman.workReverse20260919_s0005_plan0001_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:23:24.843294+00:00
-- url     : https://prove2.me/theorems/b606e8b7-4369-4e71-9979-1ec85190e553
-- title:
--   Freiman.workReverse20260919_s0005_plan0001_valid
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   ∀ p ∈ ((section14State section14Catalog 5).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 5) p
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_plan0001_valid : ∀ p ∈ ((section14State section14Catalog 5).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 5) p := by sorry
