-- Prove2me | Theorems.hex_9d.hex_a3.Thm_GlobalTheory_ExtFunctor_genProd_insert_min
-- name    : GlobalTheory.ExtFunctor.genProd_insert_min
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:28.658127+00:00
-- url     : https://prove2.me/theorems/9da30783-2b55-5b3c-858a-1b7a9d9d9e2b
-- title:
--   Ext Functor: gen Prod insert min
-- statement:
--   The Ext Functor construction uses the gen Prod insert min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L80-L84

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

theorem GlobalTheory.ExtFunctor.genProd_insert_min (φ : Matrix (Fin m) (Fin m) ℂ) {a : Fin m} {T : Finset (Fin m)}
    (ha : ∀ x ∈ T, a < x) : genProd φ (insert a T) = wedgeVec (φ a) (genProd φ T) := by sorry
