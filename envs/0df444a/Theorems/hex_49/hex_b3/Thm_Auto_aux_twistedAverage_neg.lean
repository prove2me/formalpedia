-- Prove2me | Theorems.hex_49.hex_b3.Thm_Auto_aux_twistedAverage_neg
-- name    : Auto.aux_twistedAverage_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:49:35.685153+00:00
-- url     : https://prove2.me/theorems/49b3b856-5a7e-5360-8737-fbe630742740
-- title:
--   Auto: aux twisted Average neg
-- statement:
--   Twisted averaging commutes with negation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L514-L529
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L514-L529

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

theorem Auto.aux_twistedAverage_neg {n : ℕ}
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (u : ℝ → ℝ) :
    twistedAverage (-u) (fun i x ↦ f i x) =
      -twistedAverage u (fun i x ↦ f i x) := by sorry
