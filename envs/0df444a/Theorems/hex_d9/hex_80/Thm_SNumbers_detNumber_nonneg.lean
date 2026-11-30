-- Prove2me | Theorems.hex_d9.hex_80.Thm_SNumbers_detNumber_nonneg
-- name    : SNumbers.detNumber_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T04:36:15.611887+00:00
-- url     : https://prove2.me/theorems/d980b087-ca08-5ba8-abcd-291b75ecf24b
-- title:
--   SNumbers: det Number nonneg
-- statement:
--   The SNumbers construction uses the det Number nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/MaxDifference.lean#L209-L210
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/MaxDifference.lean#L209-L210

module
public import Definitions.hex_89.hex_07.Def_SNumbers_Inequalities
public import Definitions.hex_d9.hex_38.Def_SNumbers_PiLpCoordinates
public import Definitions.hex_9f.hex_5e.Def_BasicResults_Determinant
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
set_option autoImplicit true
@[expose] public section
public section
universe u
open ContinuousLinearMap
open scoped Pointwise
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem SNumbers.detNumber_nonneg (S : X →L[𝕜] Y) (k : ℕ) : 0 ≤ detNumber S k := by sorry
