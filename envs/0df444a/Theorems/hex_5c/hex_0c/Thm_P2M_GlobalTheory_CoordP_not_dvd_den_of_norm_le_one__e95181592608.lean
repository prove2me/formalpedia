-- Prove2me | Theorems.hex_5c.hex_0c.Thm_P2M_GlobalTheory_CoordP_not_dvd_den_of_norm_le_one__e95181592608
-- name    : P2M_GlobalTheory_CoordP_not_dvd_den_of_norm_le_one__e95181592608
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:18.549212+00:00
-- url     : https://prove2.me/theorems/5c0c434e-2ac9-5192-96e2-d93a2ab2b6c7
-- title:
--   P2 M Global Theory Coord P not dvd den of norm le one  e95181592608: P2 M Global Theory Coord P not dvd den of norm le one  e95181592608
-- statement:
--   The P2 M Global Theory Coord P not dvd den of norm le one  e95181592608 construction uses the P2 M Global Theory Coord P not dvd den of norm le one  e95181592608 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L14-L32

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_da.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIdealMulSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CoordP
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_CoordP_not_dvd_den_of_norm_le_one__e95181592608 (c : ℚ) (hc : ‖(c : ℚ_[p])‖ ≤ 1) : ¬ p ∣ c.den := by sorry

alias «GlobalTheory».«CoordP».«not_dvd_den_of_norm_le_one'» := P2M_GlobalTheory_CoordP_not_dvd_den_of_norm_le_one__e95181592608
