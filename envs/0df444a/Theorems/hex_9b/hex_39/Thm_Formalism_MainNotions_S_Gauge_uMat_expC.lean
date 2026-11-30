-- Prove2me | Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC
-- name    : Formalism.MainNotions.S.Gauge.uMat_expC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:55:40.09294+00:00
-- url     : https://prove2.me/theorems/9b399089-4446-498c-b5bb-32de1e942a8d
-- title:
--   Gauge: u Mat exp C
-- statement:
--   The Gauge construction uses the u Mat exp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensB.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensB.lean#L16-L17

import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.uMat_expC (ε : Fin n → Bool) (t : EL ε) : uMat (expC ε t) = Matrix.of (thetaExp ε t) := by sorry
