-- Prove2me | Theorems.hex_78.hex_6c.Thm_Auto_aux_thetaPrimitive_phi0_decay_three
-- name    : Auto.aux_thetaPrimitive_phi0_decay_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:34.653309+00:00
-- url     : https://prove2.me/theorems/786cc5c6-ec44-44d7-8d95-621a9ecff3ad
-- title:
--   Auto: aux theta Primitive phi0 decay three
-- statement:
--   A third-order physical decay bound for `phi0`, reused in `thetaPrimitive`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3618-L3665
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3618-L3665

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

theorem Auto.aux_thetaPrimitive_phi0_decay_three (b : windowBasedBumpFunctions) (u : ℝ) :
    |b.phi0 u| ≤ (2 : ℝ) ^ (3 + 2) * C_uniPair * bracketBump u ^ 3 := by sorry
