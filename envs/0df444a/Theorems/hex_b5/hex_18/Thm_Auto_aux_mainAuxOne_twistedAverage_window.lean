-- Prove2me | Theorems.hex_b5.hex_18.Thm_Auto_aux_mainAuxOne_twistedAverage_window
-- name    : Auto.aux_mainAuxOne_twistedAverage_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:13.755101+00:00
-- url     : https://prove2.me/theorems/b518b1de-1d6e-4839-b6f6-784f2650643b
-- title:
--   Auto: aux main Aux One twisted Average window
-- statement:
--   The Auto construction uses the aux main Aux One twisted Average window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L485-L491
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L485-L491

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

theorem Auto.aux_mainAuxOne_twistedAverage_window {n : ℕ} (psi : SchwartzMap ℝ ℝ)
    (s : ℝ) (hs : 0 < s)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    twistedAverage (aux_mainAuxOne_windowSchwartz psi s hs) f =
      twistedAverageAtScale s (fun x ↦ psi x) f := by sorry
