-- Prove2me | Theorems.hex_bf.hex_84.Thm_Auto_aux_twistedAverage_sub_of_memLp
-- name    : Auto.aux_twistedAverage_sub_of_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:51:50.055808+00:00
-- url     : https://prove2.me/theorems/bf8441cc-f0bb-5335-9b51-348582545072
-- title:
--   Auto: aux twisted Average sub of mem Lp
-- statement:
--   Twisted averaging respects subtraction of square-integrable scalar kernels.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L532-L539
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L532-L539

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

theorem Auto.aux_twistedAverage_sub_of_memLp {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (u v : ℝ → ℝ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    twistedAverage (u - v) (fun i x ↦ f i x) =
      twistedAverage u (fun i x ↦ f i x) - twistedAverage v (fun i x ↦ f i x) := by sorry
