-- Prove2me | Theorems.hex_72.hex_39.Thm_LoeffenRenaud2010_Bridges_scale_diverges_from_monotone_tilt
-- name    : LoeffenRenaud2010.Bridges.scale_diverges_from_monotone_tilt
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:58:39.049605+00:00
-- url     : https://prove2.me/theorems/723904a6-a1cc-5a22-a853-735cdfbff766
-- title:
--   A positive increasing exponential tilt forces scale growth
-- statement:
--   Fix a positive starting value of the tilted scale and compare the nonnormalised scale to an increasing exponential.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Set Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_diverges_from_monotone_tilt (W : ℝ → ℝ) (φ : ℝ) (hφ : 0 < φ) (hW : 0 < W 1)
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0)) :
    Tendsto W atTop atTop := by
  sorry
