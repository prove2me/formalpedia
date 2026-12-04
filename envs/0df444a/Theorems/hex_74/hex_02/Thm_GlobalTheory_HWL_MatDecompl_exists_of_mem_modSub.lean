-- Prove2me | Theorems.hex_74.hex_02.Thm_GlobalTheory_HWL_MatDecompl_exists_of_mem_modSub
-- name    : GlobalTheory.HWL.MatDecompl.exists_of_mem_modSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:33:27.832838+00:00
-- url     : https://prove2.me/theorems/74025086-0fb7-54a8-8528-ffcb8665b083
-- title:
--   Mat Decompl: exists of mem mod Sub
-- statement:
--   The Mat Decompl construction uses the exists of mem mod Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L146-L149

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}

theorem GlobalTheory.HWL.MatDecompl.exists_of_mem_modSub {io : E →+* R} {X : Matrix n n R} (h : X ∈ matS (modSub io p)) :
    ∃ (e : Matrix n n E) (r : Matrix n n R), X = io.mapMatrix e + (p : R) • r := by sorry
