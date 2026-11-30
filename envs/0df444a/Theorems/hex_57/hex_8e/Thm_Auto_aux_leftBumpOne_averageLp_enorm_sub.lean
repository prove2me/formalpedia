-- Prove2me | Theorems.hex_57.hex_8e.Thm_Auto_aux_leftBumpOne_averageLp_enorm_sub
-- name    : Auto.aux_leftBumpOne_averageLp_enorm_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:28:45.569969+00:00
-- url     : https://prove2.me/theorems/578e67d0-083d-57dd-a91e-c90201eaa55c
-- title:
--   Auto: aux left Bump One average Lp enorm sub
-- statement:
--   The Auto construction uses the aux left Bump One average Lp enorm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9836-L9851
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9836-L9851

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

theorem Auto.aux_leftBumpOne_averageLp_enorm_sub {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (s t : ℝ) :
    (‖aux_leftBumpOne_averageLp hn phi f s -
        aux_leftBumpOne_averageLp hn phi f t‖₊ : ℝ≥0∞) =
      eLpNorm
        (fun x ↦ twistedAverageAtScale s (fun u ↦ phi u) (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f.1 i y) x)
        2 volume := by sorry
