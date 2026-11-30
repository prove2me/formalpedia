-- Prove2me | Theorems.hex_a5.hex_0a.Thm_GlobalTheory_GLm_inMir_one
-- name    : GlobalTheory.GLm.inMir_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:52:01.067581+00:00
-- url     : https://prove2.me/theorems/a50ae29f-e38c-4df9-8d2a-6376cd5be5ab
-- title:
--   GLm: in Mir one
-- statement:
--   The GLm construction uses the in Mir one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsMirClass.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsMirClass.lean#L71-L71

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.inMir_one (n : ℕ) : InMir (1 : Mt g n) := by sorry
