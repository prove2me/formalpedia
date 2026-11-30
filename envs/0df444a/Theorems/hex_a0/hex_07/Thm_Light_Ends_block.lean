-- Prove2me | Theorems.hex_a0.hex_07.Thm_Light_Ends_block
-- name    : Light.Ends.block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:26:48.23773+00:00
-- url     : https://prove2.me/theorems/a0072826-3b87-4c65-9d1c-ca1d1341d9e0
-- title:
--   Ends: block
-- statement:
--   **Blocks.**  A block that runs safely from σ ends within any T ≥ s.blockCost, in the state
--   s.after σ.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Rules.lean#L158-L160
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Rules.lean#L158-L160

module
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}

theorem Light.Ends.block {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop} (h : s.Runs lim σ Q)
    (hT : s.blockCost ≤ T := by
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;>
            first
            | omega
            | (ring_nf; omega))) :
    Ends lim P d s σ T Q := by sorry
