-- Prove2me | Theorems.hex_ae.hex_2f.Thm_Auto_aux_kernelSequenceSeminorm_odd_subsequence_le
-- name    : Auto.aux_kernelSequenceSeminorm_odd_subsequence_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:11.373445+00:00
-- url     : https://prove2.me/theorems/ae2f0de7-0a49-5790-b198-b5ae2941cff2
-- title:
--   Auto: aux kernel Sequence Seminorm odd subsequence le
-- statement:
--   A pointwise-positive kernel sequence controls its odd-indexed subsequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3437-L3564
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3437-L3564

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

theorem Auto.aux_kernelSequenceSeminorm_odd_subsequence_le {n : ℕ} (hn : 2 ≤ n)
    (M : KernelSequence 1) (hM : MemKernelSequence 1 M)
    (hpos : ∀ (j : ℤ) (F : NormalizedFunctionTuple n),
      0 ≤ prismForm n 1 (by omega) (by omega) (M j) (fun q => F.1 q))
    (C : ℝ)
    (hbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤ ENNReal.ofReal C) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => M (2 * j + 1)) ≤
      ENNReal.ofReal
        (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) * C) := by sorry
