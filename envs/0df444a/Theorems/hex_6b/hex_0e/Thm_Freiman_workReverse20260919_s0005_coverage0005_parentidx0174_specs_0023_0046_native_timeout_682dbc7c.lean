-- Prove2me | Theorems.hex_6b.hex_0e.Thm_Freiman_workReverse20260919_s0005_coverage0005_parentidx0174_specs_0023_0046_native_timeout_682dbc7c
-- name    : Freiman.workReverse20260919_s0005_coverage0005_parentidx0174_specs_0023_0046_native_timeout_682dbc7c
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T04:25:02.663991+00:00
-- url     : https://prove2.me/theorems/6b0edb3a-fb3f-41ee-83ce-f9d081e54ab6
-- title:
--   Freiman.workReverse20260919_s0005_coverage0005_parentidx0174_specs_0023_0046_native_timeout_682dbc7c
-- statement:
--   Exact original state5 coverage generator on this strict specification slice; all original goals, state-specific records and branch cases retained.
--
--   ∀ gs ∈ (((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 23).take 23, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 174 gs.1 j
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_coverage0005_parentidx0174_specs_0023_0046_native_timeout_682dbc7c : ∀ gs ∈ (((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 23).take 23, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 5 174 gs.1 j := by sorry
