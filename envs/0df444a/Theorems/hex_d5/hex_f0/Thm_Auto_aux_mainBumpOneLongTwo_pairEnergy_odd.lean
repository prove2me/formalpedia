-- Prove2me | Theorems.hex_d5.hex_f0.Thm_Auto_aux_mainBumpOneLongTwo_pairEnergy_odd
-- name    : Auto.aux_mainBumpOneLongTwo_pairEnergy_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:48.213306+00:00
-- url     : https://prove2.me/theorems/d5f02c0f-9893-5cfe-9dd3-7e4779cd7839
-- title:
--   Auto: aux main Bump One Long Two pair Energy odd
-- statement:
--   The Auto construction uses the aux main Bump One Long Two pair Energy odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2621-L2632
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2621-L2632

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

theorem Auto.aux_mainBumpOneLongTwo_pairEnergy_odd {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (a : ℤ → ℝ) (r : ℕ) :
    aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) =
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((fun z => a (z + 1)) (2 * (r : ℤ)))
              (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((fun z => a (z + 1)) (2 * (r : ℤ) + 1))
              (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 := by sorry
