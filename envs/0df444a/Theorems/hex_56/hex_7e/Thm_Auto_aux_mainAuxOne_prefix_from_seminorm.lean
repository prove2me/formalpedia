-- Prove2me | Theorems.hex_56.hex_7e.Thm_Auto_aux_mainAuxOne_prefix_from_seminorm
-- name    : Auto.aux_mainAuxOne_prefix_from_seminorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:27:29.627399+00:00
-- url     : https://prove2.me/theorems/567efd9b-70ff-4cbb-b0b6-74b85d4e28c8
-- title:
--   Auto: aux main Aux One prefix from seminorm
-- statement:
--   The Auto construction uses the aux main Aux One prefix from seminorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L419-L469
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L419-L469

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainAuxOne_prefix_from_seminorm {n : ℕ} (hn : 2 ≤ n)
    (M : KernelSequence 1) (C : ℝ)
    (hM : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤ ENNReal.ofReal C)
    (J : ℕ) (hJ : 0 < J) (F : NormalizedFunctionTuple n) :
    ENNReal.ofReal
      |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
        (fun i => F.1 i)| ≤
      ENNReal.ofReal C * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
