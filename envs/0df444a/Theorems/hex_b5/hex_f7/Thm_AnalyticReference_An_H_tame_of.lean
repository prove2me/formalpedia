-- Prove2me | Theorems.hex_b5.hex_f7.Thm_AnalyticReference_An_H_tame_of
-- name    : AnalyticReference.An.H.tame_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:59.99262+00:00
-- url     : https://prove2.me/theorems/b5f7cfa8-af14-5d66-9528-08610154d4d3
-- title:
--   H: tame of
-- statement:
--   The H construction uses the tame of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L36-L55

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

theorem AnalyticReference.An.H.tame_of {ε C₁ C₂ e : ℝ} (hε : 0 < ε) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (he : 0 ≤ e)
    (h : ∀ t : Fin n → ℂ, ‖t‖ < ε → ‖t‖ < 1 → (∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f t ∧ |f t| ≤ C₁ * Real.log (logR a t) ∧
        ‖fderiv ℝ f t‖ ≤ C₂ * logR a t ^ e * Real.exp (logR a t / 2)) : Tame a f := by sorry
