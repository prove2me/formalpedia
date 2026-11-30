-- Prove2me | Theorems.hex_9e.hex_80.Thm_AnalyticReference_An_H_add
-- name    : AnalyticReference.An.H.add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:56.671558+00:00
-- url     : https://prove2.me/theorems/9e80d4ef-ac97-5880-82d2-2a038bc5d0dc
-- title:
--   H: add
-- statement:
--   The H construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L57-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L57-L79

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.H.add (hf : Tame a f) (hg : Tame a g) : Tame a fun t => f t + g t := by sorry
