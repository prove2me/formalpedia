-- Prove2me | Theorems.hex_91.hex_15.Thm_Freiman_section14_s0007_coverage0005_parentidx0010_specs_0032_0040
-- name    : Freiman.section14_s0007_coverage0005_parentidx0010_specs_0032_0040
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:14:55.294749+00:00
-- url     : https://prove2.me/theorems/91154076-d32c-489a-be99-fc96cb801b62
-- title:
--   Freiman.section14_s0007_coverage0005_parentidx0010_specs_0032_0040
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_coverage0005_parentidx0010_specs_0032_0040 : ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j := by sorry
