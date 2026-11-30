-- Prove2me | Theorems.hex_c8.hex_63.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_not_lt
-- name    : GlobalTheory.ExtFunctor.sgn_erase_of_not_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:28.839697+00:00
-- url     : https://prove2.me/theorems/c86307fe-3e08-55eb-acab-3d18a13fffbb
-- title:
--   Ext Functor: sgn erase of not lt
-- statement:
--   The Ext Functor construction uses the sgn erase of not lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L33-L36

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

theorem GlobalTheory.ExtFunctor.sgn_erase_of_not_lt {k l : Fin m} {S : Finset (Fin m)} (h : ¬ k < l) :
    sgn l (S.erase k) = sgn l S := by sorry
