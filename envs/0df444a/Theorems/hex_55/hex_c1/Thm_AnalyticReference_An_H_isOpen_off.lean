-- Prove2me | Theorems.hex_55.hex_c1.Thm_AnalyticReference_An_H_isOpen_off
-- name    : AnalyticReference.An.H.isOpen_off
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:33.861221+00:00
-- url     : https://prove2.me/theorems/55c12330-27b0-59c6-9c19-96ecb303fda7
-- title:
--   H: is Open off
-- statement:
--   The H construction uses the is Open off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L104-L114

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

theorem AnalyticReference.An.H.isOpen_off (n a : ℕ) : IsOpen {t : Fin n → ℂ | ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0} := by sorry
