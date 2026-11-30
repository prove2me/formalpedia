-- Prove2me | Theorems.hex_6f.hex_e4.Thm_Light_MatAt_congr_below
-- name    : Light.MatAt.congr_below
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:35:08.943843+00:00
-- url     : https://prove2.me/theorems/6fe4cc8a-30c4-48e0-86e2-b2177ca4b52a
-- title:
--   Mat At: congr below
-- statement:
--   A matrix that lies below e is still there in a memory that agrees below e.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L216-L218
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L216-L218

module
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
public import Definitions.hex_62.hex_2a.Def_Submission_ThreeSumApsp_Lang_Regions
public import Definitions.hex_e0.hex_26.Def_Submission_ThreeSumApsp_Util_Index
public import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.Positivity
public import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
set_option autoImplicit false
public section
open Light
open ThreeSumApsp
variable {μ μ' μ'' : ℕ → ℤ} {a b n : ℕ} {l l₁ l₂ : List ℤ} {x : ℤ}

theorem Light.MatAt.congr_below {n k e : ℕ} {A : Matrix (Fin n) (Fin k) ℤ} (h : MatAt μ a A)
    (hlow : ∀ x < e, μ' x = μ x) (hle : a + n * k ≤ e) : MatAt μ' a A := by sorry
