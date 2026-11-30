-- Prove2me | Theorems.hex_d1.hex_6d.Thm_Formalism_MainNotions_S_Gauge_exp_reindex
-- name    : Formalism.MainNotions.S.Gauge.exp_reindex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:32.059143+00:00
-- url     : https://prove2.me/theorems/d16d55dd-f208-5346-bb56-7fc810f54062
-- title:
--   Gauge: exp reindex
-- statement:
--   The Gauge construction uses the exp reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L25-L36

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
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem Formalism.MainNotions.S.Gauge.exp_reindex (e : α ≃ β) (X : Matrix α α ℂ) :
    NormedSpace.exp (reindex e e X) = reindex e e (NormedSpace.exp X) := by sorry
