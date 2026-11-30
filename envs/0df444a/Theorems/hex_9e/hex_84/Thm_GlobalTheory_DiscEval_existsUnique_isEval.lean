-- Prove2me | Theorems.hex_9e.hex_84.Thm_GlobalTheory_DiscEval_existsUnique_isEval
-- name    : GlobalTheory.DiscEval.existsUnique_isEval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:03.540824+00:00
-- url     : https://prove2.me/theorems/9e84a807-9a3c-48fa-9d47-4c4078c8463e
-- title:
--   Disc Eval: exists Unique is Eval
-- statement:
--   The Disc Eval construction uses the exists Unique is Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L147-L150

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.existsUnique_isEval [IsAdicComplete (Ideal.span {(p : C)}) C] (hi : Function.Injective i)
    (hp : IsUnit (p : B)) (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L) {x : C}
    (hx : ∃ M : ℕ, (p : C) ∣ x ^ M) : ∃! y : B, IsEval p i κ L (i x) y := by sorry
