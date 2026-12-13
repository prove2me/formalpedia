-- Prove2me | Theorems.hex_a1.hex_17.Thm_KLP2012_Bridges_logConvexScaleFromMixture
-- name    : KLP2012.Bridges.logConvexScaleFromMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:23.06548+00:00
-- url     : https://prove2.me/theorems/a1171687-87bc-5b1e-90b5-1a90d16ccc66
-- title:
--   A nonzero negative-exponent mixture makes the positive scale derivative strictly log-convex
-- statement:
--   A nonzero negative-exponent mixture makes the positive scale derivative strictly log-convex.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.logConvexScaleFromMixture (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : 0<μ (Ioi 0))
    (A p : ℝ) (hA : 0<A) (hp : 0<p) (W : ℝ → ℝ)
    (hW : ∀ x>0,W x=A*Real.exp (p*x) - ∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ) :
    (∀ x>0,0<deriv W x) ∧ StrictConvexOn ℝ (Ioi 0) (fun x=>Real.log (deriv W x))  := by sorry
