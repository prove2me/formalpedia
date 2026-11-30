-- Prove2me | Theorems.hex_71.hex_bd.Thm_Auto_aux_twistedAverageAtScale_hasDerivAt
-- name    : Auto.aux_twistedAverageAtScale_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:20.054823+00:00
-- url     : https://prove2.me/theorems/71bd3f41-ac4a-5ce5-ad6c-d8fa668e24b9
-- title:
--   Auto: aux twisted Average At Scale has Deriv At
-- statement:
--   The scale derivative of a twisted average.  This is the differentiability
--   interface used by the final short/long-variation argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1388-L1395
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1388-L1395

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_twistedAverageAtScale_hasDerivAt
    {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun r ↦ twistedAverageAtScale r (fun u ↦ phi u) (fun i y ↦ f i y) x)
      (-t⁻¹ * twistedAverageAtScale t (aux_tBump phi) (fun i y ↦ f i y) x) t := by sorry
