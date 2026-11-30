-- Prove2me | Theorems.hex_56.hex_68.Thm_Auto_aux_mainBumpOneLongTwo_chain_pairEnergy_eq
-- name    : Auto.aux_mainBumpOneLongTwo_chain_pairEnergy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:59.140172+00:00
-- url     : https://prove2.me/theorems/56680c82-4083-5e12-9f39-d79c2b776b67
-- title:
--   Auto: aux main Bump One Long Two chain pair Energy eq
-- statement:
--   The Auto construction uses the aux main Bump One Long Two chain pair Energy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2634-L2645
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2634-L2645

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

theorem Auto.aux_mainBumpOneLongTwo_chain_pairEnergy_eq {n : ℕ} (a : ℤ → ℝ) (J : ℕ)
    (k : aux_dyadicChain J)
    (ha : ∀ j : Fin (J + 1), a (j : ℤ) = (2 : ℝ) ^ (k.1 j))
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (j : Fin J) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume ^ 2 = aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a j := by sorry
