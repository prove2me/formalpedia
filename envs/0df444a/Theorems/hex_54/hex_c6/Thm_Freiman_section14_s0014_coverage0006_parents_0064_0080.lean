-- Prove2me | Theorems.hex_54.hex_c6.Thm_Freiman_section14_s0014_coverage0006_parents_0064_0080
-- name    : Freiman.section14_s0014_coverage0006_parents_0064_0080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T00:53:00.245675+00:00
-- url     : https://prove2.me/theorems/54c68f21-69a7-4385-9cd5-cefcdb6833c2
-- title:
--   Freiman.section14_s0014_coverage0006_parents_0064_0080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 6).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 64).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_coverage0006_parents_0064_0080 : ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 6).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 14)).drop 64).take 16, section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j := by sorry
