-- Prove2me | Theorems.hex_da.hex_af.Thm_P2M_UpperTheory_Esk_OrbitalSingularIntegrals_torusIntegrable_kernel__8e5f76be889e
-- name    : P2M_UpperTheory_Esk_OrbitalSingularIntegrals_torusIntegrable_kernel__8e5f76be889e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:56:23.479998+00:00
-- url     : https://prove2.me/theorems/daaf779f-622a-4b0a-98ad-eb87c0b81d0f
-- title:
--   P2 M Upper Theory Esk Orbital Singular Integrals torus Integrable kernel  8e5f76be889e: P2 M Upper Theory Esk Orbital Singular Integrals torus Integrable kernel  8e5f76be889e
-- statement:
--   The P2 M Upper Theory Esk Orbital Singular Integrals torus Integrable kernel  8e5f76be889e construction uses the P2 M Upper Theory Esk Orbital Singular Integrals torus Integrable kernel  8e5f76be889e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L20-L26

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_27.hex_f5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ContinuousCompTorusMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitalSingularIntegrals
open Complex Metric MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.Osgood
open scoped Real

theorem P2M_UpperTheory_Esk_OrbitalSingularIntegrals_torusIntegrable_kernel__8e5f76be889e {n : ℕ} {f : (Fin n → ℂ) → ℂ} {c z : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) (hz : z ∈ ball c r) :
    TorusIntegrable (fun ζ => (∏ i, (ζ i - z i)⁻¹) * f ζ) c (fun _ => r) := by sorry

alias «UpperTheory».«Esk».«OrbitalSingularIntegrals».«torusIntegrable_kernel'» := P2M_UpperTheory_Esk_OrbitalSingularIntegrals_torusIntegrable_kernel__8e5f76be889e
