-- Prove2me | Theorems.hex_9b.hex_fa.Thm_GlobalTheory_Per_AinfComplete_eq_zero_of_haus
-- name    : GlobalTheory.Per.AinfComplete.eq_zero_of_haus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:14:59.764197+00:00
-- url     : https://prove2.me/theorems/9bfa88e0-1cdf-50b7-ad5f-d2959c000ef6
-- title:
--   Ainf Complete: eq zero of haus
-- statement:
--   The Ainf Complete construction uses the eq zero of haus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L97-L101

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {A : Type*} [CommRing A]

theorem GlobalTheory.Per.AinfComplete.eq_zero_of_haus (p : A) [h : IsHausdorff (span {p}) A] (x : A)
    (hx : ∀ n, x ∈ span {p ^ n}) : x = 0 := by sorry
