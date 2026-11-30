-- Prove2me | Theorems.hex_5a.hex_23.Thm_Auto_aux_mainAuxOne_extend_dyadic_chain
-- name    : Auto.aux_mainAuxOne_extend_dyadic_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:23:56.667682+00:00
-- url     : https://prove2.me/theorems/5a234ebc-8098-5f36-8155-cfdb303093be
-- title:
--   Auto: aux main Aux One extend dyadic chain
-- statement:
--   Extend the finite dyadic scales selected by a `TwistedDyadicChain` to a
--   multiplicatively spaced bi-infinite sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L318-L368
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L318-L368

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

theorem Auto.aux_mainAuxOne_extend_dyadic_chain (J : ℕ) (hJ : 0 < J)
    (k : aux_dyadicChain J) :
    ∃ a : ℤ → ℝ, SpacedSequence a ∧
      ∀ j : Fin J, a (j : ℤ) = (2 : ℝ) ^ (k.1 j.castSucc) := by sorry
