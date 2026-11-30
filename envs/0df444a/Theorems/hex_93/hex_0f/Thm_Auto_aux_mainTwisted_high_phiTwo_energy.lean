-- Prove2me | Theorems.hex_93.hex_0f.Thm_Auto_aux_mainTwisted_high_phiTwo_energy
-- name    : Auto.aux_mainTwisted_high_phiTwo_energy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:19.474553+00:00
-- url     : https://prove2.me/theorems/930fc62c-ea00-5692-8509-adec83fbd57c
-- title:
--   Auto: aux main Twisted high phi Two energy
-- statement:
--   The Auto construction uses the aux main Twisted high phi Two energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12525-L12599
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12525-L12599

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
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real

theorem Auto.aux_mainTwisted_high_phiTwo_energy {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (J : ℕ) (hJ : 0 < J) (t : aux_scaleChain J)
    (hC : 0 ≤ C_leftBumpOne n) :
    ∑ j : Fin J, (∑' q : ℕ, eLpNorm
      (fun x ↦ twistedAverageAtScale (t.1 j.succ)
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x -
        twistedAverageAtScale (t.1 j.castSucc)
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x) 2 volume) ^ 2 ≤
      ENNReal.ofReal (64 * C_leftBumpOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
