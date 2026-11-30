-- Prove2me | Theorems.hex_c0.hex_02.Thm_Auto_aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
-- name    : Auto.aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:57.414971+00:00
-- url     : https://prove2.me/theorems/c0027ee3-4c6a-5022-a154-98b2113c2fb9
-- title:
--   Auto: aux left Bump One Short integral Fct Kernel plane diagonal fourier eq
-- statement:
--   The Auto construction uses the aux left Bump One Short integral Fct Kernel plane diagonal fourier eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5777-L5798
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5777-L5798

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

theorem Auto.aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
    (psi : SchwartzMap ℝ ℝ) (z : ℝ) :
    aux_planeFourier
      (fun v : RealPlane => integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))
      (WithLp.toLp 2 ![z, -z]) =
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * z) *
          FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (-(t * z)) *
            ((t⁻¹ : ℝ) : ℂ) := by sorry
