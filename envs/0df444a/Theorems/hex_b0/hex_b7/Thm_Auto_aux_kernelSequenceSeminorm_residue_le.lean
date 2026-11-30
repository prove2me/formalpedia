-- Prove2me | Theorems.hex_b0.hex_b7.Thm_Auto_aux_kernelSequenceSeminorm_residue_le
-- name    : Auto.aux_kernelSequenceSeminorm_residue_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:34.399341+00:00
-- url     : https://prove2.me/theorems/b0b7e741-460b-5a5a-bd29-2909ec8882bc
-- title:
--   Auto: aux kernel Sequence Seminorm residue le
-- statement:
--   The Auto construction uses the aux kernel Sequence Seminorm residue le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5657-L5757
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5657-L5757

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

theorem Auto.aux_kernelSequenceSeminorm_residue_le {n : ℕ} (hn : 2 ≤ n)
    (M : KernelSequence 1) (hM : MemKernelSequence 1 M) (C : ℝ)
    (hbound : ∀ s : Fin 11,
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => M (11 * j + (s.1 : ℤ))) ≤ ENNReal.ofReal C) :
    kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (11 * C) := by sorry
