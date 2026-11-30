-- Prove2me | Theorems.hex_56.hex_4b.Thm_GlobalTheory_ThetaPoisson_adelicFourierPi_thetaFn
-- name    : GlobalTheory.ThetaPoisson.adelicFourierPi_thetaFn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:57.359131+00:00
-- url     : https://prove2.me/theorems/564badd6-001c-5f7b-a28d-d618901aa5c4
-- title:
--   Theta Poisson: adelic Fourier Pi theta Fn
-- statement:
--   The Theta Poisson construction uses the adelic Fourier Pi theta Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L237-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L237-L250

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

theorem GlobalTheory.ThetaPoisson.adelicFourierPi_thetaFn (f : 𝓢(Fin n → Cinf E, ℂ)) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin n → Af E)
    (y : Fin n → Ad E) :
    adelicFourierPi E (thetaFn f J η) y =
      infFourier f (fun i => pInf E (y i)) * (finiteAdelicChar E (∑ i, η i * pFin E (y i)) : ℂ) *
        (latt n (traceDualIdeal E J)).indicator 1 (fun i => pFin E (y i)) *
        ((finiteMeasurePi E (latt n J)).toReal : ℂ) := by sorry
