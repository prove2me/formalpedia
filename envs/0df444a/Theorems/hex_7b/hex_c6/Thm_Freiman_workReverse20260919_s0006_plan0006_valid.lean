-- Prove2me | Theorems.hex_7b.hex_c6.Thm_Freiman_workReverse20260919_s0006_plan0006_valid
-- name    : Freiman.workReverse20260919_s0006_plan0006_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T05:42:31.277983+00:00
-- url     : https://prove2.me/theorems/7bc6390e-8c64-44dd-bac2-6bb88aec95b2
-- title:
--   Freiman.workReverse20260919_s0006_plan0006_valid
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   ∀ p ∈ ((section14State section14Catalog 6).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 6) p
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_plan0006_valid : ∀ p ∈ ((section14State section14Catalog 6).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 6) p := by sorry
