-- Prove2me | Theorems.hex_a4.hex_5e.Thm_GlobalTheory_T_log_det_comparable_gram_bound
-- name    : GlobalTheory.T.log_det_comparable_gram_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:35.359047+00:00
-- url     : https://prove2.me/theorems/a45e1a70-393b-4b05-99e3-76aacb04e8b3
-- title:
--   T: log det comparable gram bound
-- statement:
--   The T construction uses the log det comparable gram bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetGramSubharmonicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetGramSubharmonicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c2.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetGramSubharmonic
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_47.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetGramSubharmonicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_det_comparable_gram_bound : ∀ (n k : ℕ) (G G₀ : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin k) ℂ) (m : ℝ), 1 ≤ m → G₀.PosDef → G.PosDef → ((m : ℂ) • G₀ - G).PosSemidef → ((m : ℂ) • G - G₀).PosSemidef → LinearIndependent ℂ Vᵀ → |Real.log (Vᴴ * G * V).det.re - Real.log (Vᴴ * G₀ * V).det.re| ≤ k * Real.log m := by sorry
