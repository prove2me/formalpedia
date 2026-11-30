-- Prove2me | Theorems.hex_8a.hex_eb.Thm_GlobalTheory_ExtFunctor_wedge_single
-- name    : GlobalTheory.ExtFunctor.wedge_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:51.339967+00:00
-- url     : https://prove2.me/theorems/8aeb630b-8064-48e2-8236-0d2582143990
-- title:
--   Ext Functor: wedge single
-- statement:
--   The Ext Functor construction uses the wedge single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L129-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L129-L145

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

theorem GlobalTheory.ExtFunctor.wedge_single (i : Fin m) (S : Finset (Fin m)) :
    wedge i (Pi.single S (1 : ℂ)) = if i ∈ S then 0 else sgn i S • Pi.single (insert i S) 1 := by sorry
