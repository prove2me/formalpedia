-- Prove2me | Theorems.hex_80.hex_1f.Thm_GlobalTheory_Per_AinfComplete_perfection_tails
-- name    : GlobalTheory.Per.AinfComplete.perfection_tails
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:13:34.603848+00:00
-- url     : https://prove2.me/theorems/801f18ef-f1bc-5314-9633-39d15add64ad
-- title:
--   Ainf Complete: perfection tails
-- statement:
--   The Ainf Complete construction uses the perfection tails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L206-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L206-L239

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
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

theorem GlobalTheory.Per.AinfComplete.perfection_tails {y : Perfection R p} (hy : IsNilpotent (Perfection.coeff R p 0 y)) :
    Tails y := by sorry
