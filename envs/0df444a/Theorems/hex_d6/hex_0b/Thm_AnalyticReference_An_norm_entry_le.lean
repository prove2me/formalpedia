-- Prove2me | Theorems.hex_d6.hex_0b.Thm_AnalyticReference_An_norm_entry_le
-- name    : AnalyticReference.An.norm_entry_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:10.417883+00:00
-- url     : https://prove2.me/theorems/d60b998d-badc-4d83-bf23-e4fa00984983
-- title:
--   An: norm entry le
-- statement:
--   The An construction uses the norm entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L130-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L130-L147

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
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
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}

theorem AnalyticReference.An.norm_entry_le {Γ : Matrix (Fin r) (Fin r) ℂ} {K : ℝ} (hΓ : Γ.PosSemidef)
    (h : ((K : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ).PosSemidef) (p q : Fin r) : ‖Γ p q‖ ≤ K := by sorry
