-- Prove2me | Theorems.hex_52.hex_a1.Thm_Auto_aux_mainTwisted_delta_expand
-- name    : Auto.aux_mainTwisted_delta_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:03.242199+00:00
-- url     : https://prove2.me/theorems/52a13907-4e18-573e-ac7c-55c429a65fa2
-- title:
--   Auto: aux main Twisted delta expand
-- statement:
--   The Auto construction uses the aux main Twisted delta expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11421-L11451
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11421-L11451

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
open Filter Finset Topology

theorem Auto.aux_mainTwisted_delta_expand (b : windowBasedBumpFunctions) (N : ℕ) :
    aux_mainTwisted_delta b N =
      fun x => windowBasedBumpFunctions.phiZero b ((N + 1 : ℕ) : ℤ) x +
        (windowBasedBumpFunctions.phiOne b (-((N + 1 : ℕ) : ℤ)) x +
          windowBasedBumpFunctions.phiTwo b (-((N + 1 : ℕ) : ℤ)) x) := by sorry
