-- Prove2me | Theorems.hex_92.hex_13.Thm_Freiman_section14_s0015_coverage0001_all
-- name    : Freiman.section14_s0015_coverage0001_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T21:18:26.482789+00:00
-- url     : https://prove2.me/theorems/9213a538-72a8-4072-becc-17091e4d3005
-- title:
--   Freiman.section14_s0015_coverage0001_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 15).plans.drop 1).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 15), section14Recorded section14Catalog 15 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_coverage0001_all : ∀ pl ∈ ((section14State section14Catalog 15).plans.drop 1).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 15), section14Recorded section14Catalog 15 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 15 b.branch gs.1 j := by sorry
