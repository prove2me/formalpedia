-- Prove2me | Theorems.hex_62.hex_60.Thm_AnalyticReference_An_Tame_const_mul
-- name    : AnalyticReference.An.Tame.const_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:17.661132+00:00
-- url     : https://prove2.me/theorems/6260fa60-8e2a-5f1b-958e-1b83c35b8b6e
-- title:
--   Tame: const mul
-- statement:
--   The Tame construction uses the const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L14-L15

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_75.hex_ce.Thm_AnalyticReference_An_H_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.Tame.const_mul (c : ℝ) (hf : Tame a f) : Tame a fun t => c * f t := by sorry
