-- Prove2me | Theorems.hex_a0.hex_50.Thm_GlobalTheory_KernHol_anti_exponent
-- name    : GlobalTheory.KernHol.anti_exponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:38.523532+00:00
-- url     : https://prove2.me/theorems/a0500fd6-9b55-5cd2-b29e-d408cc317363
-- title:
--   Kern Hol: anti exponent
-- statement:
--   The Kern Hol construction uses the anti exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L70-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean#L70-L111

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {r : ℕ}

theorem GlobalTheory.KernHol.anti_exponent (G L A S : Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (hG : IsUnit G.det)
    (hH : Gᴴ = G) (hL : IsUnit L.det) (hS : Sᵀ = S) (hSS : S * S = 1)
    (hc : S * (L⁻¹ᵀ * G * A⁻¹) = (L⁻¹ᵀ * G * A⁻¹) * S) (ha : conj a = -a)
    (hY : IsUnit (imH (a • ((L⁻¹ * S * L)ᵀ * G))).det) :
    ((2 * I)⁻¹ * a) • (S * (L⁻¹ᵀ * G * (imH (a • ((L⁻¹ * S * L)ᵀ * G)))⁻¹ * G * A⁻¹) +
      (L⁻¹ᵀ * G * (imH (a • ((L⁻¹ * S * L)ᵀ * G)))⁻¹ * G * A⁻¹) * S) = L⁻¹ᵀ * G * A⁻¹ := by sorry
