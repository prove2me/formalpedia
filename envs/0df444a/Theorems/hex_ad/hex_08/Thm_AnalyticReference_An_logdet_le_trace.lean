-- Prove2me | Theorems.hex_ad.hex_08.Thm_AnalyticReference_An_logdet_le_trace
-- name    : AnalyticReference.An.logdet_le_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:24:40.415133+00:00
-- url     : https://prove2.me/theorems/ad0897a7-6c72-42a3-8b7c-7529e81b21f8
-- title:
--   An: logdet le trace
-- statement:
--   The An construction uses the logdet le trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L25-L40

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

theorem AnalyticReference.An.logdet_le_trace {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : Z.PosDef) :
    Real.log Z.det.re ≤ Z.trace.re - r := by sorry
