-- Prove2me | Theorems.hex_cb.hex_50.Thm_GlobalTheory_T_measurable_cusp_weight_family
-- name    : GlobalTheory.T.measurable_cusp_weight_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:08.27513+00:00
-- url     : https://prove2.me/theorems/cb50573e-7f51-45a5-84ae-93d821451481
-- title:
--   T: measurable cusp weight family
-- statement:
--   The T construction uses the measurable cusp weight family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasurableCuspWeightFamilyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasurableCuspWeightFamilyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_95.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasurableCuspWeightFamily
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_48.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasurableCuspWeightFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurable_cusp_weight_family : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (X : Type) [MeasurableSpace X] (R : X → RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ), (∀ x, (R x).form = form) → (∀ I, Measurable fun x => (R x).nz σ I) → (∀ x, BddAbove {y | ∃ I, (R x).IsCusp I ∧ y = -Real.log ((R x).nz σ I)}) → Measurable fun x => (R x).cuspW σ := by sorry
