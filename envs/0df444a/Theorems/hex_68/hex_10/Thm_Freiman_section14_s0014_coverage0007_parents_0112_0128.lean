-- Prove2me | Theorems.hex_68.hex_10.Thm_Freiman_section14_s0014_coverage0007_parents_0112_0128
-- name    : Freiman.section14_s0014_coverage0007_parents_0112_0128
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:09:40.598547+00:00
-- url     : https://prove2.me/theorems/6810923f-686a-4608-80c4-b4c35f88ce29
-- title:
--   Freiman.section14_s0014_coverage0007_parents_0112_0128
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 7).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 112).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_coverage0007_parents_0112_0128 : ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 7).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 112).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j := by sorry
