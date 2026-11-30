-- Prove2me | Theorems.hex_86.hex_e3.Thm_Freiman_section14_s0015_coverage0005_parentidx0010_specs_0080_0084
-- name    : Freiman.section14_s0015_coverage0005_parentidx0010_specs_0080_0084
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T20:34:53.929985+00:00
-- url     : https://prove2.me/theorems/86e38c05-de4e-41ad-b278-37e8eb31560c
-- title:
--   Freiman.section14_s0015_coverage0005_parentidx0010_specs_0080_0084
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 80).take 4, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_coverage0005_parentidx0010_specs_0080_0084 : ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 80).take 4, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 10 gs.1 j := by sorry
