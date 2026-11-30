-- Prove2me | Theorems.hex_5f.hex_c1.Thm_Formalism_MainNotions_S_Gauge_realV_mem_of_inG
-- name    : Formalism.MainNotions.S.Gauge.realV_mem_of_inG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:50.886546+00:00
-- url     : https://prove2.me/theorems/5fc19c71-540b-5d4e-9728-8c0307b3f9f8
-- title:
--   Gauge: real V mem of in G
-- statement:
--   The Gauge construction uses the real V mem of in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L117-L118

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator

theorem Formalism.MainNotions.S.Gauge.realV_mem_of_inG {ε : Fin n → Bool} {X : MxC n} (h : Formalism.REAL.inG ε X) : realV X ∈ gLie ε := by sorry
