-- Prove2me | Theorems.hex_8c.hex_41.Thm_Auto_aux_nonWhitneyCorrectionSequence_mem
-- name    : Auto.aux_nonWhitneyCorrectionSequence_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:53.669209+00:00
-- url     : https://prove2.me/theorems/8c417b78-bfde-5cf5-b3e8-a48b0d0ebed7
-- title:
--   Auto: aux non Whitney Correction Sequence mem
-- statement:
--   The Auto construction uses the aux non Whitney Correction Sequence mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3154-L3160
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3154-L3160

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_nonWhitneyCorrectionSequence_mem
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ) :
    MemKernelSequence 1
      (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) := by sorry
