-- Prove2me | Theorems.hex_9b.hex_e5.Thm_Formalism_MainNotions_S_Gauge_gaugeDens_of_parts
-- name    : Formalism.MainNotions.S.Gauge.gaugeDens_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:31.525255+00:00
-- url     : https://prove2.me/theorems/9be5f9e6-ac3a-50be-a1af-065bd82ffbd5
-- title:
--   Gauge: gauge Dens of parts
-- statement:
--   The Gauge construction uses the gauge Dens of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensB.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensB.lean#L52-L54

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

theorem Formalism.MainNotions.S.Gauge.gaugeDens_of_parts (ε : Fin n → Bool) (h1 : ChartNhd ε) (h2 : TransC ε) (h3 : JacInv ε) (h4 : LocInvOf ε)
    (h5 : BallFormOf ε) (h6 : DensOfBall ε) : GaugeDens ε := by sorry
