-- Prove2me | Theorems.hex_ce.hex_5c.Thm_Formalism_MainNotions_S_Gauge_upqIn
-- name    : Formalism.MainNotions.S.Gauge.upqIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:56.492815+00:00
-- url     : https://prove2.me/theorems/ce5cc6ef-982b-5f15-9787-0dbb4e6a8fad
-- title:
--   Gauge: upq In
-- statement:
--   The Gauge construction uses the upq In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L69-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L69-L89

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n P Q : ℕ}

theorem Formalism.MainNotions.S.Gauge.upqIn (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : UpqIn ε e := by sorry
