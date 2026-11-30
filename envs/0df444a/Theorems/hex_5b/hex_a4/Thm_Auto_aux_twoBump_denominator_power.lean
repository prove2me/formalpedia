-- Prove2me | Theorems.hex_5b.hex_a4.Thm_Auto_aux_twoBump_denominator_power
-- name    : Auto.aux_twoBump_denominator_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:28.864059+00:00
-- url     : https://prove2.me/theorems/5ba4d62a-dcd9-4aa7-b697-bc6fb0946e6a
-- title:
--   Auto: aux two Bump denominator power
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this is
--   the weighted power estimate used after normalizing the two scales.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6789-L6808
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6789-L6808

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_twoBump_denominator_power {A B r n D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hDle : D ≤ A + r * B) :
    D ^ n ≤ 2 ^ (n - 1) * (A ^ n + r * B ^ n) := by sorry
