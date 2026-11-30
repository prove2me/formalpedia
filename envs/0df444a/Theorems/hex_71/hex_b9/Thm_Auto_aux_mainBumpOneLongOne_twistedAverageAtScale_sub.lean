-- Prove2me | Theorems.hex_71.hex_b9.Thm_Auto_aux_mainBumpOneLongOne_twistedAverageAtScale_sub
-- name    : Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:12.728347+00:00
-- url     : https://prove2.me/theorems/71b93296-7983-59d5-bb1b-cf45594b9f6a
-- title:
--   Auto: aux main Bump One Long One twisted Average At Scale sub
-- statement:
--   The Auto construction uses the aux main Bump One Long One twisted Average At Scale sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2134-L2178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2134-L2178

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

theorem Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_sub {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (s : ℝ) (hs : s ≠ 0) :
    twistedAverageAtScale s (fun u => phi0 u - phi1 u) (fun i x => f i x) =
      twistedAverageAtScale s (fun u => phi0 u) (fun i x => f i x) -
        twistedAverageAtScale s (fun u => phi1 u) (fun i x => f i x) := by sorry
