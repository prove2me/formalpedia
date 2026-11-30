-- Prove2me | Theorems.hex_d1.hex_01.Thm_AnalyticReference_An_H_pshAt0_logdet
-- name    : AnalyticReference.An.H.pshAt0_logdet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:27.859759+00:00
-- url     : https://prove2.me/theorems/d10129c9-a726-5003-9daf-c91f5e8894de
-- title:
--   H: psh At0 logdet
-- statement:
--   The H construction uses the psh At0 logdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0Logdet.lean#L133-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0Logdet.lean#L133-L299

import Definitions.hex_4e.hex_da.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogdet
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Definitions.hex_4d.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivializationStatement
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
variable {n : ℕ}

theorem AnalyticReference.An.H.pshAt0_logdet {k r : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n 0 k Λ)
    (U : Fin r → (Fin n → ℂ) → Fin k → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ) (hρ : 0 < ρ)
    (hU : ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 1)) (hli : LinearIndependent ℂ fun j => U j 0) :
    PshAt0 fun t => Real.log (HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π t)).det.re := by sorry
