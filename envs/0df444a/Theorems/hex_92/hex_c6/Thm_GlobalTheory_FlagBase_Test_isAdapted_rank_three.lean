-- Prove2me | Theorems.hex_92.hex_c6.Thm_GlobalTheory_FlagBase_Test_isAdapted_rank_three
-- name    : GlobalTheory.FlagBase.Test.isAdapted_rank_three
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:04:09.699233+00:00
-- url     : https://prove2.me/theorems/92c65ce0-ab12-593f-aa86-3b2d2771c1b5
-- title:
--   Test: is Adapted rank three
-- statement:
--   The Test construction uses the is Adapted rank three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlVolEqTsumSlabVol.lean#L44-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlVolEqTsumSlabVol.lean#L44-L101

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem GlobalTheory.FlagBase.Test.isAdapted_rank_three (cm : Formalism.BasicNotions.CMData F E) :
    IsAdapted (ofSigns cm ![true, false, true]) (ofSigns cm ![true]) (RingEquiv.refl E) 1 (a := 1) (fun _ => 1)
      (lineFlag E) (fun _ => intLat E 1) 1 (fun _ => colM (E := E) ![1, 1, 0]) (fun _ => colM (E := E) ![0, -1, 1])
      (colM (E := E) ![1, 1, -1]) := by sorry
