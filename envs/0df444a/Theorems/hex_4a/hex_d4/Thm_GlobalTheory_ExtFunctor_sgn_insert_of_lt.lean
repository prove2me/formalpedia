-- Prove2me | Theorems.hex_4a.hex_d4.Thm_GlobalTheory_ExtFunctor_sgn_insert_of_lt
-- name    : GlobalTheory.ExtFunctor.sgn_insert_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:44.738543+00:00
-- url     : https://prove2.me/theorems/4ad415de-9dcb-4ea5-a639-32a8e1a70a03
-- title:
--   Ext Functor: sgn insert of lt
-- statement:
--   The Ext Functor construction uses the sgn insert of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L86-L90

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.ExtFunctor.sgn_insert_of_lt {a i : Fin m} {T : Finset (Fin m)} (ha : a ∉ T) (h : a < i) :
    sgn i (insert a T) = - sgn i T := by sorry
