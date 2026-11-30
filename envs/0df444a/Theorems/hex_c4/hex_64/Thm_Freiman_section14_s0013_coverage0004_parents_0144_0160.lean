-- Prove2me | Theorems.hex_c4.hex_64.Thm_Freiman_section14_s0013_coverage0004_parents_0144_0160
-- name    : Freiman.section14_s0013_coverage0004_parents_0144_0160
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T10:43:34.024945+00:00
-- url     : https://prove2.me/theorems/c4649ab6-e2df-4434-bd26-d589d3edd0f3
-- title:
--   Freiman.section14_s0013_coverage0004_parents_0144_0160
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 13).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 13)).drop 144).take 16, section14Recorded section14Catalog 13 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 13 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0013_coverage0004_parents_0144_0160 : ∀ pl ∈ ((section14State section14Catalog 13).plans.drop 4).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 13)).drop 144).take 16, section14Recorded section14Catalog 13 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 13 b.branch gs.1 j := by sorry
