-- Prove2me | Theorems.hex_a0.hex_b3.Thm_Freiman_section14_s0003_coverage0005_parentidx0010_specs_0008_0016
-- name    : Freiman.section14_s0003_coverage0005_parentidx0010_specs_0008_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:01:25.057968+00:00
-- url     : https://prove2.me/theorems/a0b375ec-8def-4a8e-82c7-3f58758383a8
-- title:
--   Freiman.section14_s0003_coverage0005_parentidx0010_specs_0008_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 8).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_coverage0005_parentidx0010_specs_0008_0016 : ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 8).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 3 10 gs.1 j := by sorry
