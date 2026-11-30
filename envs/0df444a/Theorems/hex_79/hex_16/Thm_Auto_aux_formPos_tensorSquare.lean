-- Prove2me | Theorems.hex_79.hex_16.Thm_Auto_aux_formPos_tensorSquare
-- name    : Auto.aux_formPos_tensorSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:00:09.392394+00:00
-- url     : https://prove2.me/theorems/7916c1c6-9076-5353-aff0-4dec8b373401
-- title:
--   Auto: aux form Pos tensor Square
-- statement:
--   The tensor-square specialization in Lemma `Auto.formPos`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1122-L1167
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1122-L1167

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

theorem Auto.aux_formPos_tensorSquare {n : ℕ} (hn : 1 ≤ n) (psi : ℝ → ℝ)
    (hpsi : MemW0 psi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn
      (fun u ↦ psi (u.1 0) * psi (u.2 0)) (fun i x ↦ F i x) := by sorry
