-- Prove2me | Theorems.hex_9c.hex_51.Thm_GlobalTheory_Mem_Num_Chosen_iota_inv
-- name    : GlobalTheory.Mem.Num.Chosen.iota_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:49:12.436481+00:00
-- url     : https://prove2.me/theorems/9c517842-2bf1-579b-a746-06dcc8fda417
-- title:
--   Chosen: iota inv
-- statement:
--   The Chosen construction uses the iota inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyThickCardLeCyclicOrder.lean#L307-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyThickCardLeCyclicOrder.lean#L307-L307

import Mathlib
import Definitions.hex_6b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvenCeil
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Num
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits NumberField
open GlobalTheory.Mem.Num.Chosen

theorem GlobalTheory.Mem.Num.Chosen.iota_inv (φ : Formalism.HC.Frame) (t : φ.A) : φ.iotaInv (φ.tau1 t).2 = t := by sorry
