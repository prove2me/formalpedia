-- Prove2me | Theorems.hex_88.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_gram_det_log_size
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gram_det_log_size
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:15:54.312809+00:00
-- url     : https://prove2.me/theorems/88e775b3-baf0-4dce-af90-c37b0e1fa097
-- title:
--   PB: gram det log size
-- statement:
--   The PB construction uses the gram det log size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetGramSubharmonic.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetGramSubharmonic.lean#L9-L10

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramSize
import Definitions.hex_c2.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetGramSubharmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.gram_det_log_size : ∀ (n k : ℕ) (G G₀ : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin k) ℂ) (m : ℝ), 1 ≤ m → G₀.PosDef → G.PosDef → ((m : ℂ) • G₀ - G).PosSemidef → ((m : ℂ) • G - G₀).PosSemidef → LinearIndependent ℂ Vᵀ → |Real.log (Vᴴ * G * V).det.re - Real.log (Vᴴ * G₀ * V).det.re| ≤ k * Real.log m := by sorry
