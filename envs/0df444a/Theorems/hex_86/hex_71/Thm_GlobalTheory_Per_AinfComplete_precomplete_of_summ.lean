-- Prove2me | Theorems.hex_86.hex_71.Thm_GlobalTheory_Per_AinfComplete_precomplete_of_summ
-- name    : GlobalTheory.Per.AinfComplete.precomplete_of_summ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:20.245477+00:00
-- url     : https://prove2.me/theorems/86711a60-20a0-56ec-80ce-26b369d3231a
-- title:
--   Ainf Complete: precomplete of summ
-- statement:
--   The Ainf Complete construction uses the precomplete of summ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L48-L63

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

theorem GlobalTheory.Per.AinfComplete.precomplete_of_summ {y : A} (h : Summ y) : IsPrecomplete (span {y}) A := by sorry
