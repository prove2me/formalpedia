-- Prove2me | Theorems.hex_82.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de
-- name    : P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:57:57.961806+00:00
-- url     : https://prove2.me/theorems/82e3eb65-224f-5dad-a3d4-61ec86e6d333
-- title:
--   P2 M Ground Theory Heights  Heights Cut Off Boundary Bound measurable chart Dens 139c3ef937de: P2 M Ground Theory Heights  Heights Cut Off Boundary Bound measurable chart Dens 139c3ef937de
-- statement:
--   The P2 M Ground Theory Heights  Heights Cut Off Boundary Bound measurable chart Dens 139c3ef937de construction uses the P2 M Ground Theory Heights  Heights Cut Off Boundary Bound measurable chart Dens 139c3ef937de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCutOffBoundaryBound.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCutOffBoundaryBound.lean#L70-L78

import Mathlib
import Definitions.hex_3d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCutOffBoundaryBound
import Definitions.hex_04.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCutOffBoundaryParts
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_5a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_OsgoodSeparate
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.CutOffBoundaryBound
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hJ : J.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d) (hA : IsFiniteProjection J A)
    {f : (Fin n → ℂ) → ℝ} (hf : ContinuousOn f (zeroSet J)) {ψ : Fin d → (Fin n → ℂ) → ℝ}
    (hψ : ∀ i, SmoothNear (zeroSet J) (ψ i)) : Measurable (chartDens J A f ψ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CutOffBoundaryBound».«measurable_chartDens» := P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de
