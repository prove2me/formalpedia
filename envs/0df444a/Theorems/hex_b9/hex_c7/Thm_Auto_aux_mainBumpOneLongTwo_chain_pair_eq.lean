-- Prove2me | Theorems.hex_b9.hex_c7.Thm_Auto_aux_mainBumpOneLongTwo_chain_pair_eq
-- name    : Auto.aux_mainBumpOneLongTwo_chain_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:44.227163+00:00
-- url     : https://prove2.me/theorems/b9c73592-2f1c-524b-874c-c8647c88ca86
-- title:
--   Auto: aux main Bump One Long Two chain pair eq
-- statement:
--   The Auto construction uses the aux main Bump One Long Two chain pair eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2578-L2596
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2578-L2596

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

theorem Auto.aux_mainBumpOneLongTwo_chain_pair_eq {n : ℕ} (a : ℤ → ℝ) (J : ℕ)
    (k : aux_dyadicChain J)
    (ha : ∀ j : Fin (J + 1), a (j : ℤ) = (2 : ℝ) ^ (k.1 j))
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (j : Fin J) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume ^ 2 =
    eLpNorm
      (fun x ↦ twistedAverageAtScale (a (j : ℤ)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale (a ((j : ℤ) + 1)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume ^ 2 := by sorry
