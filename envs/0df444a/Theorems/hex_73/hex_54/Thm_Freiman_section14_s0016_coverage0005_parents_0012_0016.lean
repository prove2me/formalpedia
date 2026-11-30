-- Prove2me | Theorems.hex_73.hex_54.Thm_Freiman_section14_s0016_coverage0005_parents_0012_0016
-- name    : Freiman.section14_s0016_coverage0005_parents_0012_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:01:50.731661+00:00
-- url     : https://prove2.me/theorems/735417aa-1cf7-4798-ae96-ffc2f2c405c8
-- title:
--   Freiman.section14_s0016_coverage0005_parents_0012_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 16)).drop 12).take 4, section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_coverage0005_parents_0012_0016 : ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 16)).drop 12).take 4, section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j := by sorry
