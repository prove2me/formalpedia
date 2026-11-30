-- Prove2me | Theorems.hex_76.hex_23.Thm_Auto_aux_twistedAverageAtScale_oneRescaled
-- name    : Auto.aux_twistedAverageAtScale_oneRescaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:05:30.478621+00:00
-- url     : https://prove2.me/theorems/7623d87d-e8c5-5c0c-a47e-49a6abb9b1e1
-- title:
--   Auto: aux twisted Average At Scale one Rescaled
-- statement:
--   Auxiliary scale-composition identity for the rescaling lemma `lem:rescaling`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L44-L55
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L44-L55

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

theorem Auto.aux_twistedAverageAtScale_oneRescaled {n : ℕ} (phi : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (t lambda : ℝ)
    (ht : 0 < t) (hlambda : 0 < lambda) :
    twistedAverageAtScale t (aux_oneRescaled lambda phi) f =
      twistedAverageAtScale (t * lambda) phi f := by sorry
