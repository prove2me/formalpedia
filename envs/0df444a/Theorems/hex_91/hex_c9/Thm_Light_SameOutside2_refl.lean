-- Prove2me | Theorems.hex_91.hex_c9.Thm_Light_SameOutside2_refl
-- name    : Light.SameOutside2.refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:32:44.48996+00:00
-- url     : https://prove2.me/theorems/91c985d4-4e04-451f-a1b4-3405a0bc2fd5
-- title:
--   Same Outside2: refl
-- statement:
--   The Same Outside2 construction uses the refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L147-L147
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L147-L147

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
public import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl

set_option autoImplicit false
public section
open Light
open ThreeSumApsp
variable {μ μ' μ'' : ℕ → ℤ} {a b n : ℕ} {l l₁ l₂ : List ℤ} {x : ℤ}

theorem Light.SameOutside2.refl {m : ℕ} : SameOutside2 μ μ a n b m := by sorry
