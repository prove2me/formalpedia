-- Prove2me | Theorems.hex_ac.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_rho_2b0072a49548
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_rho_2b0072a49548
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:49.377257+00:00
-- url     : https://prove2.me/theorems/ace2ba19-a1a4-5074-8b06-a4760b5d19a8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure measurable rho 2b0072a49548: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure measu
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure measurable rho 2b0072a49548 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure measurable rho 2b0072a49548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L42-L43

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_rho_2b0072a49548 (m : ConeMetric ℂ J) (hm : IsSmoothMetric m) : Measurable m.ρ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionL2SymmetricMeasure».«measurable_rho» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_rho_2b0072a49548
