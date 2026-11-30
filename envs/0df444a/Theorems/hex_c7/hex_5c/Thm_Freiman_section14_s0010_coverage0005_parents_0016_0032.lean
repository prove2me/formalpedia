-- Prove2me | Theorems.hex_c7.hex_5c.Thm_Freiman_section14_s0010_coverage0005_parents_0016_0032
-- name    : Freiman.section14_s0010_coverage0005_parents_0016_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T16:13:43.346781+00:00
-- url     : https://prove2.me/theorems/c75c32fc-fc4e-4e89-9a1a-ae9aa1bb2e5c
-- title:
--   Freiman.section14_s0010_coverage0005_parents_0016_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 16).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_coverage0005_parents_0016_0032 : ∀ pl ∈ ((section14State section14Catalog 10).plans.drop 5).take 1, ∀ b ∈ ((section14Parents section14Catalog (section14State section14Catalog 10)).drop 16).take 16, section14Recorded section14Catalog 10 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 10 b.branch gs.1 j := by sorry
