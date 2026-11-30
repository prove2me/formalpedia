-- Prove2me | Theorems.hex_5b.hex_c8.Thm_GlobalTheory_BadCount_monicOf_injective
-- name    : GlobalTheory.BadCount.monicOf_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:37.930634+00:00
-- url     : https://prove2.me/theorems/5bc826e2-75e3-5fd7-950d-5c2191992a25
-- title:
--   Bad Count: monic Of injective
-- statement:
--   The Bad Count construction uses the monic Of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSubGoodIdempotentEqBadTupleSums.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSubGoodIdempotentEqBadTupleSums.lean#L24-L28

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module Polynomial
open GlobalTheory GlobalTheory.BadCount
open Classical
variable (D : D7)
attribute [local instance] neZeroG factG

theorem GlobalTheory.BadCount.monicOf_injective (k : Fin 2) :
    Function.Injective (Formalism.CyclotomicNorms.monicOf : (Fin D.R.r → ZMod (D.host.g k)) → (ZMod (D.host.g k))[X]) := by sorry
