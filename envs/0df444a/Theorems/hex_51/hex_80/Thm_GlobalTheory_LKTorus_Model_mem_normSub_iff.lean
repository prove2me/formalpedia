-- Prove2me | Theorems.hex_51.hex_80.Thm_GlobalTheory_LKTorus_Model_mem_normSub_iff
-- name    : GlobalTheory.LKTorus.Model.mem_normSub_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:42.239408+00:00
-- url     : https://prove2.me/theorems/5180e1b2-7425-5a43-bbda-b962687cb332
-- title:
--   Model: mem norm Sub iff
-- statement:
--   The Model construction uses the mem norm Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SubsingletonComplex.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SubsingletonComplex.lean#L21-L46

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex

theorem GlobalTheory.LKTorus.Model.mem_normSub_iff {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (c : A →ₐ[k] A)
    (a : fixU k c) :
    a ∈ normSub k c ↔ ∃ (t : kˣ) (x : Aˣ), ((a : Aˣ) : A) = algebraMap k A t * (x * c x) := by sorry
