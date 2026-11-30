-- Prove2me | Theorems.hex_79.hex_49.Thm_Freiman_section14_s0009_coverage0004_parents_0000_0016
-- name    : Freiman.section14_s0009_coverage0004_parents_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T19:08:53.284784+00:00
-- url     : https://prove2.me/theorems/7949b367-31a0-4511-9bb6-cf0d6c5e33ef
-- title:
--   Freiman.section14_s0009_coverage0004_parents_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 9).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 9)).drop 0).take 16, section14Recorded section14Catalog 9 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 9 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_coverage0004_parents_0000_0016 : ∀ pl ∈ ((section14State section14Catalog 9).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 9)).drop 0).take 16, section14Recorded section14Catalog 9 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 9 b.branch gs.1 j := by sorry
