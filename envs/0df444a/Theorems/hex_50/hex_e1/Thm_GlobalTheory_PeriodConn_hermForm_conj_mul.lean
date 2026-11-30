-- Prove2me | Theorems.hex_50.hex_e1.Thm_GlobalTheory_PeriodConn_hermForm_conj_mul
-- name    : GlobalTheory.PeriodConn.hermForm_conj_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:07:43.812259+00:00
-- url     : https://prove2.me/theorems/50e18e19-8b25-452d-920e-78a75b56160f
-- title:
--   Period Conn: herm Form conj mul
-- statement:
--   The Period Conn construction uses the herm Form conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/IsPreconnectedBlockUnits.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/IsPreconnectedBlockUnits.lean#L9-L17

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsPreconnectedBlockUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Matrix
open GlobalTheory GlobalTheory.PeriodConn
open NumberField Matrix

theorem GlobalTheory.PeriodConn.hermForm_conj_mul {g : ℕ} (Hm N : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ) :
    _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Nᵀ * Hm * N.map star) z w = _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (N.mulVec z) (N.mulVec w) := by sorry
