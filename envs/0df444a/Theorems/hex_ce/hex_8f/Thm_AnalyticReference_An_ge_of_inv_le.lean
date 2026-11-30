-- Prove2me | Theorems.hex_ce.hex_8f.Thm_AnalyticReference_An_ge_of_inv_le
-- name    : AnalyticReference.An.ge_of_inv_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:54.932679+00:00
-- url     : https://prove2.me/theorems/ce8ffea1-fe1f-56d5-9cef-51c51ee0b15a
-- title:
--   An: ge of inv le
-- statement:
--   The An construction uses the ge of inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L97-L111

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

theorem AnalyticReference.An.ge_of_inv_le {Γ : Matrix (Fin r) (Fin r) ℂ} {K : ℝ} (hK : 0 < K) (hΓ : Γ.PosDef)
    (h : ((K : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ⁻¹).PosSemidef) :
    (Γ - ((K⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef := by sorry
