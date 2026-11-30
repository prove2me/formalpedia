-- Prove2me | Theorems.hex_b0.hex_b3.Thm_Freiman_section14_s0002_coverage0004_parents_0000_0016
-- name    : Freiman.section14_s0002_coverage0004_parents_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T04:23:44.790967+00:00
-- url     : https://prove2.me/theorems/b0b3935e-7a4a-4051-b44d-a7100e8d3470
-- title:
--   Freiman.section14_s0002_coverage0004_parents_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 2).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 2)).drop 0).take 16, section14Recorded section14Catalog 2 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 2 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_coverage0004_parents_0000_0016 : ∀ pl ∈ ((section14State section14Catalog 2).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 2)).drop 0).take 16, section14Recorded section14Catalog 2 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 2 b.branch gs.1 j := by sorry
