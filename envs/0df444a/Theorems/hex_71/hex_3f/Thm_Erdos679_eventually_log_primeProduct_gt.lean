-- Prove2me | Theorems.hex_71.hex_3f.Thm_Erdos679_eventually_log_primeProduct_gt
-- name    : Erdos679.eventually_log_primeProduct_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T15:20:16.3669+00:00
-- url     : https://prove2.me/theorems/713febf3-7530-4669-92cb-5a7f3a79d575
-- title:
--   Erdos679: eventually log prime Product gt
-- statement:
--   A factorial lower bound is sufficient for the lower primorial estimate.
--
--   Source: https://github.com/AItoBit/erdos-679-additive-refutation/blob/4a53d358d1b7ade35d6f696f501c99b4d88c9e4c/Erdos679/Analytic.lean#L235-L245
-- source:
--   https://github.com/AItoBit/erdos-679-additive-refutation/blob/4a53d358d1b7ade35d6f696f501c99b4d88c9e4c/Erdos679/Analytic.lean#L235-L245

module
public import Definitions.hex_17.hex_de.Def_Erdos679_StirlingBound
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega
public import Definitions.hex_e1.hex_ba.Def_Erdos679_Analytic
set_option autoImplicit false
@[expose] public section
public section
open Filter Real
open scoped Topology
open Erdos679

theorem Erdos679.eventually_log_primeProduct_gt :
    ∀ᶠ m : ℕ in atTop, m * (log m - 2) < log (primeProduct m : ℝ) := by sorry
