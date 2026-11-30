-- Prove2me | Theorems.hex_73.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_integrable_chartDens_74489d6b3096
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandEnergy_integrable_chartDens_74489d6b3096
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:14.232643+00:00
-- url     : https://prove2.me/theorems/73fc889c-5029-4a41-8053-56dc4e68ffa0
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Energy integrable chart Dens 74489d6b3096: P2 M Ground Theory Heights  Heights Slice Band Energy integrable chart Dens 74489d6b3096
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Energy integrable chart Dens 74489d6b3096 construction uses the P2 M Ground Theory Heights  Heights Slice Band Energy integrable chart Dens 74489d6b3096 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L40-L51

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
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
open GroundTheory.Heights₂.Heights.SliceBandEnergy
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceBandEnergy_integrable_chartDens_74489d6b3096 {d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hJ : J.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d) (hA : IsFiniteProjection J A)
    {f : (Fin n → ℂ) → ℝ} (f₁ f₂ : (Fin n → ℂ) → ℝ) {φ : Fin d → (Fin n → ℂ) → ℝ} (hfm : Measurable f)
    (hφ : ∀ k, SmoothNear (zeroSet J) (φ k)) {K : ℝ}
    (hf : ∀ x ∈ zeroSet J, |f x| ≤ K * |f₁ x| + K * |f₂ x|) (h₁ : Integrable (chartAbsDens J A f₁ φ))
    (h₂ : Integrable (chartAbsDens J A f₂ φ)) : Integrable (chartDens J A f φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandEnergy».«integrable_chartDens» := P2M_GroundTheory_Heights__Heights_SliceBandEnergy_integrable_chartDens_74489d6b3096
