-- Prove2me | Theorems.hex_bc.hex_c3.Thm_Auto_aux_leftBumpOneShort_energy_eq_scaleK_prism
-- name    : Auto.aux_leftBumpOneShort_energy_eq_scaleK_prism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:34.321848+00:00
-- url     : https://prove2.me/theorems/bcc3a0d0-1e97-5044-a19b-27b89204c935
-- title:
--   Auto: aux left Bump One Short energy eq scale K prism
-- statement:
--   The Auto construction uses the aux left Bump One Short energy eq scale K prism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4953-L4968
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4953-L4968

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

theorem Auto.aux_leftBumpOneShort_energy_eq_scaleK_prism
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    ENNReal.ofReal t⁻¹ *
      eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
        (fun i x => f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_scaleK s psi t)
          (fun i x => Auto.aux_aToLambda.transformedFunctions f i x)) := by sorry
