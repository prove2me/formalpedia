-- Prove2me | Theorems.hex_a1.hex_39.Thm_ThreeSum_LocalHashMoments_mem_localValues
-- name    : ThreeSum.LocalHashMoments.mem_localValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:23:35.31417+00:00
-- url     : https://prove2.me/theorems/a139e404-ec20-4f3a-8606-eb83075da496
-- title:
--   Local Hash Moments: mem local Values
-- statement:
--   The Local Hash Moments construction uses the mem local Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LocalHashMoments.lean#L276-L280
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LocalHashMoments.lean#L276-L280

import Definitions.hex_ed.hex_7e.Def_Submission_ThreeSum_HashFamily
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Definitions.hex_eb.hex_65.Def_Submission_ThreeSum_Greedy
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Definitions.hex_2d.hex_78.Def_Submission_ThreeSum_LocalHashMoments
set_option autoImplicit false
open ThreeSum ThreeSum.LocalHashMoments
open Finset
open scoped BigOperators
open LocalGraph LocalCoverBounds
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {L h : ℕ}

theorem ThreeSum.LocalHashMoments.mem_localValues (h : ℕ) (x : LocalField h) : x ∈ localValues h := by sorry
