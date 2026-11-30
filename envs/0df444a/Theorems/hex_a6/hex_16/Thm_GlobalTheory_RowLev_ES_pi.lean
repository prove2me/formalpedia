-- Prove2me | Theorems.hex_a6.hex_16.Thm_GlobalTheory_RowLev_ES_pi
-- name    : GlobalTheory.RowLev.ES_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:42:24.039279+00:00
-- url     : https://prove2.me/theorems/a6160042-96a0-5c98-8313-d2d6552e6a6c
-- title:
--   Row Lev: ES pi
-- statement:
--   The Row Lev construction uses the ES pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L228-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L228-L243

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

theorem GlobalTheory.RowLev.ES_pi (A : ∀ k, D.nd.PlG k → Finset (ZMod (D.host.g k))[X]) :
    ES D {t | ∀ k v, t k v ∈ A k v} =
      tensAlg (ι := Σ k : Fin 2, D.nd.PlG k) (G := fun kv => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
        fun kv => ∑ f ∈ A kv.1 kv.2, D.ntypes.eSer kv.1 f := by sorry
