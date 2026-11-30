-- Prove2me | Theorems.hex_a1.hex_d8.Thm_Freiman_section14_s0007_coverage0005_parentidx0010_specs_0080_0088
-- name    : Freiman.section14_s0007_coverage0005_parentidx0010_specs_0080_0088
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:40:33.620372+00:00
-- url     : https://prove2.me/theorems/a1d8940e-28ee-4d78-9268-960f377663a2
-- title:
--   Freiman.section14_s0007_coverage0005_parentidx0010_specs_0080_0088
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 80).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_coverage0005_parentidx0010_specs_0080_0088 : ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 80).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j := by sorry
