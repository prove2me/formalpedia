-- Prove2me | Theorems.hex_9c.hex_a7.Thm_Auto_aux_mainBumpOne_dyadicJumpEnergy_const_mul
-- name    : Auto.aux_mainBumpOne_dyadicJumpEnergy_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:04.947896+00:00
-- url     : https://prove2.me/theorems/9ca772c4-7fd8-5a12-b802-c4acb3c5d387
-- title:
--   Auto: aux main Bump One dyadic Jump Energy const mul
-- statement:
--   The Auto construction uses the aux main Bump One dyadic Jump Energy const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3469-L3516
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3469-L3516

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

theorem Auto.aux_mainBumpOne_dyadicJumpEnergy_const_mul {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (J : ℕ) (k : aux_dyadicChain J) :
    aux_dyadicJumpEnergy (fun x => c * chi x) f J k =
      ENNReal.ofReal (c ^ 2) * aux_dyadicJumpEnergy chi f J k := by sorry
