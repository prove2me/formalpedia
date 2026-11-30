-- Prove2me | Theorems.hex_c3.hex_75.Thm_Auto_aux_leftBumpOneShort_continuous_aToLambda_integralFct
-- name    : Auto.aux_leftBumpOneShort_continuous_aToLambda_integralFct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:24.252677+00:00
-- url     : https://prove2.me/theorems/c37595fc-eac0-4d72-89a8-c7fcbac88fb0
-- title:
--   Auto: aux left Bump One Short continuous a To Lambda integral Fct
-- statement:
--   Continuous `A`-to-`Λ₁` for the integral kernel used in the two short estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5293-L5333
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5293-L5333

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

theorem Auto.aux_leftBumpOneShort_continuous_aToLambda_integralFct
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      ENNReal.ofReal t⁻¹ *
        eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
          (fun i x => f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM s psi)
          (fun i x => Auto.aux_aToLambda.transformedFunctions f i x)) := by sorry
