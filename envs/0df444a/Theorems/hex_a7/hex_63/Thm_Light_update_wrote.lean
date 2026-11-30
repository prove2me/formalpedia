-- Prove2me | Theorems.hex_a7.hex_63.Thm_Light_update_wrote
-- name    : Light.update_wrote
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:19:56.642831+00:00
-- url     : https://prove2.me/theorems/a763b0c1-9487-4dc2-9333-054626462af2
-- title:
--   Light: update wrote
-- statement:
--   A write outside the cells that have been written can be done first.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Regions.lean#L156-L162
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Regions.lean#L156-L162

module
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic
public import Definitions.hex_62.hex_2a.Def_Submission_ThreeSumApsp_Lang_Regions
set_option autoImplicit false
public section
open Light
variable {K K' K₁ K₂ : ℕ → Prop} {μ μ' μ'' : ℕ → ℤ} {b : ℕ}
variable {dst j : ℕ} {f : ℕ → ℤ}

theorem Light.update_wrote {y : ℕ} (hy : Outside dst j y) (w : ℤ) :
    Function.update (wrote μ dst f j) y w = wrote (Function.update μ y w) dst f j := by sorry
