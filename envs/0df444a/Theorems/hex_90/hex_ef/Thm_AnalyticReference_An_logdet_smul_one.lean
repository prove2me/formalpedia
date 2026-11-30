-- Prove2me | Theorems.hex_90.hex_ef.Thm_AnalyticReference_An_logdet_smul_one
-- name    : AnalyticReference.An.logdet_smul_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:13.880144+00:00
-- url     : https://prove2.me/theorems/90ef5e6c-076d-412c-ad96-9dbcc80fca7c
-- title:
--   An: logdet smul one
-- statement:
--   The An construction uses the logdet smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L82-L84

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

theorem AnalyticReference.An.logdet_smul_one {c : ℝ} (hc : 0 < c) :
    Real.log ((c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).det.re = r * Real.log c := by sorry
