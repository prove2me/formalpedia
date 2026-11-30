-- Prove2me | Theorems.hex_70.hex_52.Thm_Auto_aux_thetaPrimitive_x_theta_integrable
-- name    : Auto.aux_thetaPrimitive_x_theta_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:23.296962+00:00
-- url     : https://prove2.me/theorems/7052292d-193f-5f3c-a85a-cecc807daec6
-- title:
--   Auto: aux theta Primitive x theta integrable
-- statement:
--   The Auto construction uses the aux theta Primitive x theta integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3919-L3950
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3919-L3950

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaPrimitive_x_theta_integrable (b : windowBasedBumpFunctions) :
    Integrable (fun x : ℝ => x * windowBasedBumpFunctions.theta b x) := by sorry
