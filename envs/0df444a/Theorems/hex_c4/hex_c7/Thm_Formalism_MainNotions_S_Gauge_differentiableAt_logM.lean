-- Prove2me | Theorems.hex_c4.hex_c7.Thm_Formalism_MainNotions_S_Gauge_differentiableAt_logM
-- name    : Formalism.MainNotions.S.Gauge.differentiableAt_logM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:29.955496+00:00
-- url     : https://prove2.me/theorems/c4c7aa72-48d1-5faa-bf97-cd49310e20c3
-- title:
--   Gauge: differentiable At log M
-- statement:
--   The Gauge construction uses the differentiable At log M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L155-L165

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

theorem Formalism.MainNotions.S.Gauge.differentiableAt_logM {ε : Fin n → Bool} {y : MxC n} (hy : y ∈ tOne ε) :
    DifferentiableAt ℝ (logM n) y := by sorry
