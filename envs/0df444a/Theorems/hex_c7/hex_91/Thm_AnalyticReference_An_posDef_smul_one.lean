-- Prove2me | Theorems.hex_c7.hex_91.Thm_AnalyticReference_An_posDef_smul_one
-- name    : AnalyticReference.An.posDef_smul_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:16:12.100854+00:00
-- url     : https://prove2.me/theorems/c791f309-504b-45b1-bf1d-e105a01be874
-- title:
--   An: pos Def smul one
-- statement:
--   The An construction uses the pos Def smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L79-L80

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

theorem AnalyticReference.An.posDef_smul_one {c : ℝ} (hc : 0 < c) : ((c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosDef := by sorry
