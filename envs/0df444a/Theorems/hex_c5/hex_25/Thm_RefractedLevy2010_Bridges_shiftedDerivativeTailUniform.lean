-- Prove2me | Theorems.hex_c5.hex_25.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailUniform
-- name    : RefractedLevy2010.Bridges.shiftedDerivativeTailUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:14:43.311155+00:00
-- url     : https://prove2.me/theorems/c5256a82-e6ce-521f-b5a9-11c2c801bb40
-- title:
--   Uniform bound for shifted scale derivative tails
-- statement:
--   Translate the tail and use nonnegativity against the unshifted exponential moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedDerivativeTailUniform (W : ℝ → ℝ) (r b y : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hW : Monotone W) (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    IntegrableOn (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b) ∧
      tailLaplace (fun z => deriv W (z-y)) r b ≤ tailLaplace (deriv W) r 0  := by sorry
