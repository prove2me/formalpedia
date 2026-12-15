-- Prove2me | Theorems.hex_d6.hex_7a.Thm_Erdos128_Slab_grotzsch_cliqueFree
-- name    : Erdos128.Slab.grotzsch_cliqueFree
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:35.330607+00:00
-- url     : https://prove2.me/theorems/d67a1f15-e043-5d29-b348-109a9151d01a
-- title:
--   The Grötzsch graph is triangle-free
-- statement:
--   The Grötzsch graph `grotzsch` (11 vertices: an outer 5-cycle, five inner vertices and an apex) contains no triangle.
--
--   _Role:_ part of the Grötzsch-graph case study for Erdős Problem 128 (erdosproblems.com/128). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Grotzsch.lean#L45-L49

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.grotzsch_cliqueFree : grotzsch.CliqueFree 3 := by sorry
