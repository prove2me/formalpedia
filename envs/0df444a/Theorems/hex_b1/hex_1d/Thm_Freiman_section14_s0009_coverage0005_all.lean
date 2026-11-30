-- Prove2me | Theorems.hex_b1.hex_1d.Thm_Freiman_section14_s0009_coverage0005_all
-- name    : Freiman.section14_s0009_coverage0005_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:28:34.266489+00:00
-- url     : https://prove2.me/theorems/b11def5e-7e7f-48cc-9729-2e3fbebddbea
-- title:
--   Freiman.section14_s0009_coverage0005_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 9).plans.drop 5).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 9), section14Recorded section14Catalog 9 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 9 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_coverage0005_all : ∀ pl ∈ ((section14State section14Catalog 9).plans.drop 5).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 9), section14Recorded section14Catalog 9 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 9 b.branch gs.1 j := by sorry
