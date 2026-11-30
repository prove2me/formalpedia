-- Prove2me | Theorems.hex_70.hex_0a.Thm_Formalism_MainNotions_S_Gauge_mp_cF
-- name    : Formalism.MainNotions.S.Gauge.mp_cF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:10:34.26298+00:00
-- url     : https://prove2.me/theorems/700a6772-c100-464a-bd5c-aef29d4571f6
-- title:
--   Gauge: mp c F
-- statement:
--   The Gauge construction uses the mp c F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MpUncurry.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MpUncurry.lean#L21-L27

import Mathlib
import Definitions.hex_1b.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MpUncurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge

theorem Formalism.MainNotions.S.Gauge.mp_cF (κ : Type*) [Fintype κ] :
    MeasurePreserving (fun y : EuclideanSpace ℝ (κ × Fin 2) => fun k => (y (k, 0) : ℂ) + (y (k, 1) : ℂ) * Complex.I)
      volume volume := by sorry
