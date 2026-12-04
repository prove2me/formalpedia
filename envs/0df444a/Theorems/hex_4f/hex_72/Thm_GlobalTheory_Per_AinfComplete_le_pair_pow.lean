-- Prove2me | Theorems.hex_4f.hex_72.Thm_GlobalTheory_Per_AinfComplete_le_pair_pow
-- name    : GlobalTheory.Per.AinfComplete.le_pair_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:20:11.031639+00:00
-- url     : https://prove2.me/theorems/4f72207c-2e5b-524d-b62a-4d5de443622d
-- title:
--   Ainf Complete: le pair pow
-- statement:
--   The Ainf Complete construction uses the le pair pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L69-L73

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

theorem GlobalTheory.Per.AinfComplete.le_pair_pow (p y : A) (n : ℕ) : span {p ^ n, y ^ n} ≤ span {p, y} ^ n := by sorry
