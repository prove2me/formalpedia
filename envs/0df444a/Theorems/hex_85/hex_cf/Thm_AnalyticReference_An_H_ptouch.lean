-- Prove2me | Theorems.hex_85.hex_cf.Thm_AnalyticReference_An_H_ptouch
-- name    : AnalyticReference.An.H.ptouch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:33.02055+00:00
-- url     : https://prove2.me/theorems/85cfbbe4-8c3f-426a-847c-7f8da3bde7b5
-- title:
--   H: ptouch
-- statement:
--   The H construction uses the ptouch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L361-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L361-L386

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

theorem AnalyticReference.An.H.ptouch (hf : ContDiffAt ℝ 2 f 0) (hg : PshAt0 g) (h0 : g 0 = f 0) (h : ∀ᶠ t in 𝓝 0, g t ≤ f t) :
    PshAt0 f := by sorry
