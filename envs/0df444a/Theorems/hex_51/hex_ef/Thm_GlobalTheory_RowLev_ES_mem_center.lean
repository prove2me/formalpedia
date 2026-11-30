-- Prove2me | Theorems.hex_51.hex_ef.Thm_GlobalTheory_RowLev_ES_mem_center
-- name    : GlobalTheory.RowLev.ES_mem_center
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:02.927792+00:00
-- url     : https://prove2.me/theorems/51efba04-b6a7-53d2-8ec6-530d2fbf5545
-- title:
--   Row Lev: ES mem center
-- statement:
--   The Row Lev construction uses the ES mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L210-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L210-L211

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}

theorem GlobalTheory.RowLev.ES_mem_center (S : Set (Tup2 D)) : ES D S ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) := by sorry
