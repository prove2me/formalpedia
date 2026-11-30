-- Prove2me | Theorems.hex_d1.hex_c3.Thm_Formalism_MainNotions_S_Gauge_logM_inG
-- name    : Formalism.MainNotions.S.Gauge.logM_inG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:36:35.991504+00:00
-- url     : https://prove2.me/theorems/d1c380d8-4df1-49db-9393-569279d125d8
-- title:
--   Gauge: log M in G
-- statement:
--   The Gauge construction uses the log M in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L92-L105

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

theorem Formalism.MainNotions.S.Gauge.logM_inG {ε : Fin n → Bool} {y : MxC n} (hy : y ∈ tOne ε) (hU : Formalism.REAL.inUJ ε y) :
    Formalism.REAL.inG ε (logM n y) ∧ NormedSpace.exp (logM n y) = y := by sorry
