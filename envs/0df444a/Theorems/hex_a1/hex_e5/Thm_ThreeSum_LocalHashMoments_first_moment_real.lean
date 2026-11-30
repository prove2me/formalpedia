-- Prove2me | Theorems.hex_a1.hex_e5.Thm_ThreeSum_LocalHashMoments_first_moment_real
-- name    : ThreeSum.LocalHashMoments.first_moment_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:23:19.487297+00:00
-- url     : https://prove2.me/theorems/a1e5259b-3159-4101-86ae-aa2272faa29e
-- title:
--   Local Hash Moments: first moment real
-- statement:
--   The Local Hash Moments construction uses the first moment real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LocalHashMoments.lean#L87-L104
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LocalHashMoments.lean#L87-L104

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

theorem ThreeSum.LocalHashMoments.first_moment_real (hsep : 2 * h < L) (target : K × K) :
    mean L h (Fintype.card K) * Fintype.card (Weight L K) / 2 ≤
      ∑ w, (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ) := by sorry
