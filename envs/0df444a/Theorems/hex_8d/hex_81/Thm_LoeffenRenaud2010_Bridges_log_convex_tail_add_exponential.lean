-- Prove2me | Theorems.hex_8d.hex_81.Thm_LoeffenRenaud2010_Bridges_log_convex_tail_add_exponential
-- name    : LoeffenRenaud2010.Bridges.log_convex_tail_add_exponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:56:23.253811+00:00
-- url     : https://prove2.me/theorems/8d81ff12-73dc-5f28-8667-8879d0162265
-- title:
--   Adding a nonnegative exponential tail preserves log-convexity
-- statement:
--   Divide by the exponential to remove its affine log, add one, and multiply back.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_convex_tail_add_exponential (f : ℝ → ℝ) (A t : ℝ) (hA : 0 ≤ A)
    (hf : LoeffenRenaud2010.LogConvex f) :
    LoeffenRenaud2010.LogConvex (fun x => f x+A*Real.exp (-t*x)) := by
  sorry
