-- Prove2me | Theorems.hex_a5.hex_21.Thm_Freiman_section14_s0016_coverage0005_parents_0008_0012
-- name    : Freiman.section14_s0016_coverage0005_parents_0008_0012
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T22:45:43.173907+00:00
-- url     : https://prove2.me/theorems/a5215f20-0301-46b6-85c5-3200f02ca100
-- title:
--   Freiman.section14_s0016_coverage0005_parents_0008_0012
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 16)).drop 8).take 4, section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_coverage0005_parents_0008_0012 : ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 16)).drop 8).take 4, section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j := by sorry
