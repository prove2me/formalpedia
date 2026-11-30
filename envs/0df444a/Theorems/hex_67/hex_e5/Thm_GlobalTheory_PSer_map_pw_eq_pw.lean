-- Prove2me | Theorems.hex_67.hex_e5.Thm_GlobalTheory_PSer_map_pw_eq_pw
-- name    : GlobalTheory.PSer.map_pw_eq_pw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:19:40.875414+00:00
-- url     : https://prove2.me/theorems/67e5a772-aa42-4f0c-9652-8928532b4d0e
-- title:
--   PSer: map pw eq pw
-- statement:
--   The PSer construction uses the map pw eq pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomTiltMapTiltFrobeniusIntegerPower.lean#L9-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomTiltMapTiltFrobeniusIntegerPower.lean#L9-L47

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_e8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPower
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
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.map_pw_eq_pw (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] [CharP F l] [PerfectRing F l]
    (ι : Fl l →+* F) (k : ℤ) (x : Fl l) : ι (GlobalTheory.PSer.pw k x) = GlobalTheory.PMonE.pw l k (ι x) := by sorry
