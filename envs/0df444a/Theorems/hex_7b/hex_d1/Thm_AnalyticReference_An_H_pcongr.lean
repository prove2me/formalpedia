-- Prove2me | Theorems.hex_7b.hex_d1.Thm_AnalyticReference_An_H_pcongr
-- name    : AnalyticReference.An.H.pcongr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:07:56.724236+00:00
-- url     : https://prove2.me/theorems/7bd19436-31b8-57a9-a7d8-23df8e882f1d
-- title:
--   H: pcongr
-- statement:
--   The H construction uses the pcongr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L237-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L237-L244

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

theorem AnalyticReference.An.H.pcongr (hf : PshAt0 f) (h : g =ᶠ[𝓝 0] f) : PshAt0 g := by sorry
