-- Prove2me | Theorems.hex_52.hex_2a.Thm_Freiman_section14_s0014_coverage0000_all
-- name    : Freiman.section14_s0014_coverage0000_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:02:41.308155+00:00
-- url     : https://prove2.me/theorems/522af736-a753-4ba7-bd2f-9f1229e1a5dd
-- title:
--   Freiman.section14_s0014_coverage0000_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 0).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 14), section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_coverage0000_all : ∀ pl ∈ ((section14State section14Catalog 14).plans.drop 0).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 14), section14Recorded section14Catalog 14 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 14 b.branch gs.1 j := by sorry
