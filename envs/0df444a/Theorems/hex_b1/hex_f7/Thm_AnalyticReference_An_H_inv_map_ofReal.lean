-- Prove2me | Theorems.hex_b1.hex_f7.Thm_AnalyticReference_An_H_inv_map_ofReal
-- name    : AnalyticReference.An.H.inv_map_ofReal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:53.583081+00:00
-- url     : https://prove2.me/theorems/b1f72641-06ae-52f1-858e-7fb334511209
-- title:
--   H: inv map of Real
-- statement:
--   The H construction uses the inv map of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtDet.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtDet.lean#L30-L36

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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
open ReciprocityTheory.AnForm Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
variable {n k r : ℕ}

theorem AnalyticReference.An.H.inv_map_ofReal {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y.PosDef) :
    Y⁻¹.map Complex.ofReal = (Y.map Complex.ofReal)⁻¹ := by sorry
