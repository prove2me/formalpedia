-- Prove2me | Theorems.hex_61.hex_02.Thm_GlobalTheory_CompanionTheory_Metric_QuotHol_differentiableOn_det
-- name    : GlobalTheory.CompanionTheory.Metric.QuotHol.differentiableOn_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:13.453666+00:00
-- url     : https://prove2.me/theorems/61029fd0-7fa8-5a68-b6eb-9e62cf9aa861
-- title:
--   Quot Hol: differentiable On det
-- statement:
--   The Quot Hol construction uses the differentiable On det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicLocalQuotientMap.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicLocalQuotientMap.lean#L9-L24

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_98.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.QuotHol

theorem GlobalTheory.CompanionTheory.Metric.QuotHol.differentiableOn_det {m n : ℕ} {A : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    {V : Set (Fin n → ℂ)} (hA : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) V) :
    DifferentiableOn ℂ (fun t => (A t).det) V := by sorry
