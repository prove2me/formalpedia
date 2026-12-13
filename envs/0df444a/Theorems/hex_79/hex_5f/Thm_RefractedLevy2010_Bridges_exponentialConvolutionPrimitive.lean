-- Prove2me | Theorems.hex_79.hex_5f.Thm_RefractedLevy2010_Bridges_exponentialConvolutionPrimitive
-- name    : RefractedLevy2010.Bridges.exponentialConvolutionPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:38.695752+00:00
-- url     : https://prove2.me/theorems/795f81f7-1557-50e5-9d86-341ca07889bb
-- title:
--   Exact convolution primitive for distinct real exponential rates
-- statement:
--   Evaluate the elementary exponential primitive; the rate difference is nonzero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.exponentialConvolutionPrimitive (p r b x : ℝ) (hne : p ≠ r) :
    (∫ t in b..x, Real.exp (r*(x-t))*Real.exp (p*t)) =
      (Real.exp (p*x)-Real.exp (p*b)*Real.exp (r*(x-b)))/(p-r)  := by sorry
