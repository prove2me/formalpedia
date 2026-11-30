-- Prove2me | Theorems.hex_83.hex_8e.Thm_Formalism_MainNotions_S_Gauge_zero_mem_l1B
-- name    : Formalism.MainNotions.S.Gauge.zero_mem_l1B
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:56.291904+00:00
-- url     : https://prove2.me/theorems/838efde4-db22-5b83-a6c2-7fadb35c2456
-- title:
--   Gauge: zero mem l1 B
-- statement:
--   The Gauge construction uses the zero mem l1 B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L150-L152

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.zero_mem_l1B (ε : Fin n → Bool) {r : ℝ} (hr : 0 < r) : (0 : EL ε) ∈ l1B ε r := by sorry
