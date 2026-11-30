-- Prove2me | Theorems.hex_82.hex_b8.Thm_BN_convexOn_Ici_zero_div_monotoneOn
-- name    : BN.convexOn_Ici_zero_div_monotoneOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:05.500234+00:00
-- url     : https://prove2.me/theorems/82b885d6-489d-520e-b29b-02b5e9e2292a
-- title:
--   BN: convex On Ici zero div monotone On
-- statement:
--   Convexity on `[0, ∞)` together with `f 0 = 0` makes `t ↦ f t / t`
--   nondecreasing on `(0, ∞)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L31-L44
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L31-L44

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.convexOn_Ici_zero_div_monotoneOn
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0) :
    MonotoneOn (fun t ↦ f t / t) (Ioi 0) := by sorry
