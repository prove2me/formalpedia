-- Prove2me | Theorems.hex_c1.hex_c7.Thm_norm_le_centered_numericalRadius_of_mem_spectrum_sub_smul_one
-- name    : norm_le_centered_numericalRadius_of_mem_spectrum_sub_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:56:33.296929+00:00
-- url     : https://prove2.me/theorems/c1c729b0-9846-415a-a40d-abb695008d76
-- title:
--   norm le centered numerical Radius of mem spectrum sub smul one: norm le centered numerical Radius of mem spectrum sub smul one
-- statement:
--   Every spectral value of a centered operator has modulus at most its
--   centered numerical radius.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/NumericalRange/RadiusSpectrum.lean#L107-L112
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/NumericalRange/RadiusSpectrum.lean#L107-L112

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_61.hex_2e.Def_Operator_SpectralSet_SpectrumInNR
import Definitions.hex_8b.hex_6d.Def_Operator_NumericalRange_RadiusSpectrum
set_option autoImplicit false
open Set
open scoped ENNReal InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E]

theorem norm_le_centered_numericalRadius_of_mem_spectrum_sub_smul_one
    (A : E →L[ℂ] E) (c : ℂ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (A - c • (1 : E →L[ℂ] E))) :
    ‖z‖ ≤ numericalRadius (A - c • (1 : E →L[ℂ] E)) := by sorry
