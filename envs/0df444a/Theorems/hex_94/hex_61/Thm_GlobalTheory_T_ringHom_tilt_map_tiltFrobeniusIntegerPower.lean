-- Prove2me | Theorems.hex_94.hex_61.Thm_GlobalTheory_T_ringHom_tilt_map_tiltFrobeniusIntegerPower
-- name    : GlobalTheory.T.ringHom_tilt_map_tiltFrobeniusIntegerPower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:24.787822+00:00
-- url     : https://prove2.me/theorems/9461eafb-edf6-4ab3-a5be-a52442c6cea3
-- title:
--   T: ring Hom tilt map tilt Frobenius Integer Power
-- statement:
--   The T construction uses the ring Hom tilt map tilt Frobenius Integer Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomTiltMapTiltFrobeniusIntegerPowerStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomTiltMapTiltFrobeniusIntegerPowerStatement.lean#L8-L10

import Mathlib
import Definitions.hex_e8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPower
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_7f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringHom_tilt_map_tiltFrobeniusIntegerPower : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] [CharP F l] [PerfectRing F l]
    (ι : Fl l →+* F) (k : ℤ) (x : Fl l), ι (GlobalTheory.PSer.pw k x) = GlobalTheory.PMonE.pw l k (ι x) := by sorry
