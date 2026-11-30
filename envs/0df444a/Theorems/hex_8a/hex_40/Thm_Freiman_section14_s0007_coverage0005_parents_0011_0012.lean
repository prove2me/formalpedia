-- Prove2me | Theorems.hex_8a.hex_40.Thm_Freiman_section14_s0007_coverage0005_parents_0011_0012
-- name    : Freiman.section14_s0007_coverage0005_parents_0011_0012
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:56:36.898376+00:00
-- url     : https://prove2.me/theorems/8a40052a-aee0-4bad-9141-4246d6a5624a
-- title:
--   Freiman.section14_s0007_coverage0005_parents_0011_0012
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 7).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 7)).drop 11).take 1, section14Recorded section14Catalog 7 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_coverage0005_parents_0011_0012 : ∀ pl ∈ ((section14State section14Catalog 7).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 7)).drop 11).take 1, section14Recorded section14Catalog 7 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 b.branch gs.1 j := by sorry
