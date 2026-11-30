-- Prove2me | Theorems.hex_66.hex_a1.Thm_AnalyticReference_An_logdet_inv
-- name    : AnalyticReference.An.logdet_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:15.889014+00:00
-- url     : https://prove2.me/theorems/66a158ef-4437-4c3e-931c-4a9bcb00e05e
-- title:
--   An: logdet inv
-- statement:
--   The An construction uses the logdet inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L86-L89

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

theorem AnalyticReference.An.logdet_inv {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosDef) :
    Real.log X⁻¹.det.re = -Real.log X.det.re := by sorry
