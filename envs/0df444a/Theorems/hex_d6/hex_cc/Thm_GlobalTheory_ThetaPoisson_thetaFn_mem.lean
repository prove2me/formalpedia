-- Prove2me | Theorems.hex_d6.hex_cc.Thm_GlobalTheory_ThetaPoisson_thetaFn_mem
-- name    : GlobalTheory.ThetaPoisson.thetaFn_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:34.799181+00:00
-- url     : https://prove2.me/theorems/d6ccf4f3-a552-4af6-ad32-1490fcde78f3
-- title:
--   Theta Poisson: theta Fn mem
-- statement:
--   The Theta Poisson construction uses the theta Fn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L223-L226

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

theorem GlobalTheory.ThetaPoisson.thetaFn_mem (f : 𝓢(Fin n → Cinf E, ℂ)) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin n → Af E) :
    thetaFn f J η ∈ schwartzBruhatPi E (Fin n) := by sorry
