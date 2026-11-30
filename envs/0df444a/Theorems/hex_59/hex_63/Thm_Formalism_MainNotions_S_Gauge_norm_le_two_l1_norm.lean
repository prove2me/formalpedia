-- Prove2me | Theorems.hex_59.hex_63.Thm_Formalism_MainNotions_S_Gauge_norm_le_two_l1_norm
-- name    : Formalism.MainNotions.S.Gauge.norm_le_two_l1_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:48.476395+00:00
-- url     : https://prove2.me/theorems/5963a647-c5bf-54fd-a80a-abd2d26c5f71
-- title:
--   Gauge: norm le two l1 norm
-- statement:
--   The Gauge construction uses the norm le two l1 norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L117-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L117-L136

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

theorem Formalism.MainNotions.S.Gauge.norm_le_two_l1_norm (ε : Fin n → Bool) (t : EL ε) : ‖t‖ ≤ 2 * ∑ i, ∑ j, ‖linT ε t i j‖ := by sorry
