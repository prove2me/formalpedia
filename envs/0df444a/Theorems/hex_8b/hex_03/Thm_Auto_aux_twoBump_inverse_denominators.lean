-- Prove2me | Theorems.hex_8b.hex_03.Thm_Auto_aux_twoBump_inverse_denominators
-- name    : Auto.aux_twoBump_inverse_denominators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:19.13604+00:00
-- url     : https://prove2.me/theorems/8b03b08a-587a-4528-b55a-43770d22e726
-- title:
--   Auto: aux two Bump inverse denominators
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   clears the positive normalized denominators in the pointwise estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6815-L6831
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6815-L6831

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

theorem Auto.aux_twoBump_inverse_denominators {A B D r n K : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hr : 0 < r)
    (hpow : D ^ n ≤ K * (A ^ n + r * B ^ n)) :
    r⁻¹ * A ^ (-n) * B ^ (-n) ≤
      K * D ^ (-n) * (A ^ (-n) + r⁻¹ * B ^ (-n)) := by sorry
