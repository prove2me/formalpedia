-- Prove2me | Theorems.hex_8d.hex_00.Thm_PositivityTheory_Xgp_t_gram_size
-- name    : PositivityTheory.Xgp.t_gram_size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:10:51.37554+00:00
-- url     : https://prove2.me/theorems/8d000a3e-b7f4-4e11-8cba-9a0bed4f2ce1
-- title:
--   Xgp: t gram size
-- statement:
--   The Xgp construction uses the t gram size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XGramSize.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XGramSize.lean#L26-L42

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PHermitianDetMono
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramSize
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

theorem PositivityTheory.Xgp.t_gram_size : ∀ (n k : ℕ) (G G₀ : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin k) ℂ) (m : ℝ), 1 ≤ m → G₀.PosDef → G.PosDef → ((m : ℂ) • G₀ - G).PosSemidef → ((m : ℂ) • G - G₀).PosSemidef → LinearIndependent ℂ Vᵀ → |Real.log (Vᴴ * G * V).det.re - Real.log (Vᴴ * G₀ * V).det.re| ≤ k * Real.log m := by sorry
