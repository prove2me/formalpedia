-- Prove2me | Theorems.hex_5d.hex_bc.Thm_Formalism_MainNotions_S_Gauge_setForm
-- name    : Formalism.MainNotions.S.Gauge.setForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:22:00.881049+00:00
-- url     : https://prove2.me/theorems/5dbc770d-5053-4f21-8a36-404720845298
-- title:
--   Gauge: set Form
-- statement:
--   The Gauge construction uses the set Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L104-L115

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

theorem Formalism.MainNotions.S.Gauge.setForm (ε : Fin n → Bool) : ∃ s : ℝ, 0 < s ∧ Set.InjOn (expC ε) (Metric.ball 0 s) ∧
    ∀ T : Set (EL ε), T ⊆ Metric.ball 0 s → MeasurableSet T →
      Formalism.REAL.muG ε (expC ε '' T) = ENNReal.ofReal (gaugeU ε) * ∫⁻ t in T, jd ε t := by sorry
