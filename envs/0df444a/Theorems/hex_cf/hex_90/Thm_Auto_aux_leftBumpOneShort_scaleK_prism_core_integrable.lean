-- Prove2me | Theorems.hex_cf.hex_90.Thm_Auto_aux_leftBumpOneShort_scaleK_prism_core_integrable
-- name    : Auto.aux_leftBumpOneShort_scaleK_prism_core_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:23.490767+00:00
-- url     : https://prove2.me/theorems/cf90d0c9-ffe2-48a3-92a5-75e0ab7bce1d
-- title:
--   Auto: aux left Bump One Short scale K prism core integrable
-- statement:
--   The Auto construction uses the aux left Bump One Short scale K prism core integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5248-L5273
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5248-L5273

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

theorem Auto.aux_leftBumpOneShort_scaleK_prism_core_integrable
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    Integrable (fun q : ℝ × ((RealVector 1 × ℝ) × RealVector (d + 1)) =>
      aux_leftBumpOneShort_scaleK s psi q.1 q.2.1 *
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) (0 : Fin (d + 1)))
          q.2.2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by sorry
