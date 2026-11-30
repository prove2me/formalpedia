-- Prove2me | Theorems.hex_bb.hex_7b.Thm_Formalism_MainNotions_S_Gauge_l1_entry_sum_reindex
-- name    : Formalism.MainNotions.S.Gauge.l1_entry_sum_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:40.84971+00:00
-- url     : https://prove2.me/theorems/bb7b9947-701d-5e03-a0f9-451e37fae939
-- title:
--   Gauge: l1 entry sum reindex
-- statement:
--   The Gauge construction uses the l1 entry sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfT.lean#L38-L42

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

theorem Formalism.MainNotions.S.Gauge.l1_entry_sum_reindex (e : α ≃ β) (X : Matrix α α ℂ) :
    ∑ i, ∑ j, ‖reindex e e X i j‖ = ∑ i, ∑ j, ‖X i j‖ := by sorry
