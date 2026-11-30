-- Prove2me | Theorems.hex_73.hex_3d.Thm_Freiman_section14_s0011_coverage0001_all
-- name    : Freiman.section14_s0011_coverage0001_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T16:07:33.562524+00:00
-- url     : https://prove2.me/theorems/733dda81-102b-420d-a2b2-49a41827d4a1
-- title:
--   Freiman.section14_s0011_coverage0001_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 11).plans.drop 1).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 11), section14Recorded section14Catalog 11 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 11 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_coverage0001_all : ∀ pl ∈ ((section14State section14Catalog 11).plans.drop 1).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 11), section14Recorded section14Catalog 11 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 11 b.branch gs.1 j := by sorry
