-- Prove2me | Theorems.hex_b3.hex_5f.Thm_AnalyticReference_An_logdet_le
-- name    : AnalyticReference.An.logdet_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:24:42.094132+00:00
-- url     : https://prove2.me/theorems/b35f601a-c330-436b-a79e-f3bad603a4bc
-- title:
--   An: logdet le
-- statement:
--   The An construction uses the logdet le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L42-L61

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

theorem AnalyticReference.An.logdet_le {X X₀ : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosDef) (h₀ : X₀.PosDef) :
    Real.log X.det.re ≤ Real.log X₀.det.re + (X₀⁻¹ * X).trace.re - r := by sorry
