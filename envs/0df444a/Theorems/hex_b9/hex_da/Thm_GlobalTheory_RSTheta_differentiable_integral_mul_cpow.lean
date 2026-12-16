-- Prove2me | Theorems.hex_b9.hex_da.Thm_GlobalTheory_RSTheta_differentiable_integral_mul_cpow
-- name    : GlobalTheory.RSTheta.differentiable_integral_mul_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:41:30.669462+00:00
-- url     : https://prove2.me/theorems/b9da328d-e437-58e0-8a77-84820a34ef92
-- title:
--   RSTheta: differentiable integral mul cpow
-- statement:
--   The RSTheta construction uses the differentiable integral mul cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DifferentiableIntegralMulCpow.lean#L216-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DifferentiableIntegralMulCpow.lean#L216-L240

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.ThetaPoisson GlobalTheory.ShortVecDecay
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped ComplexConjugate nonZeroDivisors ENNReal
open GlobalTheory GlobalTheory.RSTheta
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSTheta.differentiable_integral_mul_cpow {X : Type*} [MeasurableSpace X] {ν : Measure X} {Θ : X → ℂ} {δ : X → ℝ}
    (hΘ : AEStronglyMeasurable Θ ν) (hδ : Measurable δ) (h1 : ∀ᵐ g ∂ν, 1 ≤ δ g)
    (hi : ∀ x : ℝ, Integrable (fun g => ‖Θ g‖ * δ g ^ x) ν) :
    (∀ s : ℂ, Integrable (fun g => Θ g * (δ g : ℂ) ^ s) ν) ∧ Differentiable ℂ fun s : ℂ => ∫ g, Θ g * (δ g : ℂ) ^ s ∂ν := by sorry
