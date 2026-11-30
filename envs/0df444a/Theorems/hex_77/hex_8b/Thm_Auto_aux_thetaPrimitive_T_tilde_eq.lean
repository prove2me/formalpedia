-- Prove2me | Theorems.hex_77.hex_8b.Thm_Auto_aux_thetaPrimitive_T_tilde_eq
-- name    : Auto.aux_thetaPrimitive_T_tilde_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:32.828267+00:00
-- url     : https://prove2.me/theorems/778b1940-52ff-5235-a0b4-2aef228bc261
-- title:
--   Auto: aux theta Primitive T tilde eq
-- statement:
--   The Auto construction uses the aux theta Primitive T tilde eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4168-L4181
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4168-L4181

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

theorem Auto.aux_thetaPrimitive_T_tilde_eq (b : windowBasedBumpFunctions) :
    aux_sd_T (windowBasedBumpFunctions.thetaTilde b) =
      fun x : ℝ => windowBasedBumpFunctions.thetaTilde b x +
        x * windowBasedBumpFunctions.theta b x := by sorry
