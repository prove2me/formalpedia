-- Prove2me | Theorems.hex_76.hex_fb.Thm_AnalyticReference_An_H_contDiffAt_log_norm
-- name    : AnalyticReference.An.H.contDiffAt_log_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:33.671341+00:00
-- url     : https://prove2.me/theorems/76fba354-6803-543c-9b6e-4315adc4da01
-- title:
--   H: cont Diff At log norm
-- statement:
--   The H construction uses the cont Diff At log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L167-L171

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

theorem AnalyticReference.An.H.contDiffAt_log_norm {F : (Fin n → ℂ) → ℂ} {t : Fin n → ℂ} (hF : AnalyticAt ℂ F t) (h0 : F t ≠ 0)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun t => Real.log ‖F t‖) t := by sorry
