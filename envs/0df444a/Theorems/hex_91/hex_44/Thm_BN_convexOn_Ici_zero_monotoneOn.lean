-- Prove2me | Theorems.hex_91.hex_44.Thm_BN_convexOn_Ici_zero_monotoneOn
-- name    : BN.convexOn_Ici_zero_monotoneOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:22.529843+00:00
-- url     : https://prove2.me/theorems/91444a66-2b24-4548-a88c-642db755ac8f
-- title:
--   BN: convex On Ici zero monotone On
-- statement:
--   A nonnegative convex function on `[0, ∞)` with `f 0 = 0` is nondecreasing
--   there.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L48-L62
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L48-L62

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

theorem BN.convexOn_Ici_zero_monotoneOn
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    MonotoneOn f (Ici 0) := by sorry
