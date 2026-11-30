-- Prove2me | Theorems.hex_b5.hex_40.Thm_AnalyticReference_An_le_of_inv_ge
-- name    : AnalyticReference.An.le_of_inv_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:09.802954+00:00
-- url     : https://prove2.me/theorems/b5405c26-7e65-4f8d-8dfe-dfa71c158f30
-- title:
--   An: le of inv ge
-- statement:
--   The An construction uses the le of inv ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L113-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L113-L128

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

theorem AnalyticReference.An.le_of_inv_ge {Γ : Matrix (Fin r) (Fin r) ℂ} {c : ℝ} (hc : 0 < c) (hΓ : Γ.PosDef)
    (h : (Γ⁻¹ - (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef) :
    (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ).PosSemidef := by sorry
