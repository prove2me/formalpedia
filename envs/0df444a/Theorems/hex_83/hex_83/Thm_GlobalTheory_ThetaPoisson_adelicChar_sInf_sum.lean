-- Prove2me | Theorems.hex_83.hex_83.Thm_GlobalTheory_ThetaPoisson_adelicChar_sInf_sum
-- name    : GlobalTheory.ThetaPoisson.adelicChar_sInf_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:55.097403+00:00
-- url     : https://prove2.me/theorems/83838947-a913-5717-8ab9-1c1719a13b64
-- title:
--   Theta Poisson: adelic Char s Inf sum
-- statement:
--   The Theta Poisson construction uses the adelic Char s Inf sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L178-L186

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable (n : ℕ)
variable {E n}

theorem GlobalTheory.ThetaPoisson.adelicChar_sInf_sum (x u : Fin n → Cinf E) :
    (adelicChar E (sInf E (∑ i, x i * u i)) : ℂ) = (𝐞 (-∑ i, ∑ w, 2 * (x i w * u i w).re) : ℂ) := by sorry
