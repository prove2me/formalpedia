-- Prove2me | Theorems.hex_a6.hex_44.Thm_Auto_aux_formPosRaw_eq_target
-- name    : Auto.aux_formPosRaw_eq_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:09.639812+00:00
-- url     : https://prove2.me/theorems/a644a979-7078-5bba-b31d-430d93c2ae1f
-- title:
--   Auto: aux form Pos Raw eq target
-- statement:
--   The Auto construction uses the aux form Pos Raw eq target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L969-L981
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L969-L981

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

theorem Auto.aux_formPosRaw_eq_target (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    aux_formPosRaw d Psi F p =
      aux_formPosTarget d Psi F (aux_formPosShear d (aux_baseReorderOne (d + 1) p)) := by sorry
