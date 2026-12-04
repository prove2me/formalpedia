-- Prove2me | Theorems.hex_80.hex_fe.Thm_GlobalTheory_FlagBase_Test_colM_mulVec
-- name    : GlobalTheory.FlagBase.Test.colM_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:10.649323+00:00
-- url     : https://prove2.me/theorems/80fe4767-a736-55f2-93c1-2824a2b99c92
-- title:
--   Test: col M mul Vec
-- statement:
--   The Test construction uses the col M mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlVolEqTsumSlabVol.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlVolEqTsumSlabVol.lean#L41-L42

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

theorem GlobalTheory.FlagBase.Test.colM_mulVec (x : Fin 3 → E) (u : Fin 1 → E) : colM x *ᵥ u = fun a => x a * u 0 := by sorry
