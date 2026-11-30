-- Prove2me | Theorems.hex_92.hex_85.Thm_Auto_mainTwistedTheoremReductionBound
-- name    : Auto.mainTwistedTheoremReductionBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:01.28348+00:00
-- url     : https://prove2.me/theorems/9285fb17-8a51-5974-b964-ca52821bbfcf
-- title:
--   Auto: main Twisted Theorem Reduction Bound
-- statement:
--   The fixed-constant reduction-side form of Theorem
--   `Auto.aux_main_twisted_theorem`.
--   It is stated over the shared `Auto` twisted-average definitions to
--   keep imports acyclic.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12805-L12904
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12805-L12904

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

theorem Auto.mainTwistedTheoremReductionBound {n : ℕ} (hn : 2 ≤ n) :
    ∀ (J : ℕ), 0 < J → ∀ (t : Fin (J + 1) → ℝ),
      StrictMono t → (∀ j, 0 < t j) →
      ∀ f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
        (∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)) volume = 1) →
        ∑ j : Fin J, eLpNorm
            (fun x ↦ twistedAverageAtScale (t j.succ) unitIntervalIndicator
                (fun i y ↦ f i y) x -
              twistedAverageAtScale (t j.castSucc) unitIntervalIndicator
                (fun i y ↦ f i y) x)
            2 volume ^ 2 ≤
          ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal
            ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) := by sorry
