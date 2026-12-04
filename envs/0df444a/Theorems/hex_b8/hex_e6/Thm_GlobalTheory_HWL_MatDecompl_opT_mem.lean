-- Prove2me | Theorems.hex_b8.hex_e6.Thm_GlobalTheory_HWL_MatDecompl_opT_mem
-- name    : GlobalTheory.HWL.MatDecompl.opT_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:36:59.244153+00:00
-- url     : https://prove2.me/theorems/b8e64bae-0992-58ee-8710-2d6ae6808ac3
-- title:
--   Mat Decompl: op T mem
-- statement:
--   The Mat Decompl construction uses the op T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L134-L136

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

theorem GlobalTheory.HWL.MatDecompl.opT_mem {φ : R →+* R} {S : Subring R} (hφS : ∀ x ∈ S, φ x ∈ S) {X Y : Matrix n n R}
    (hX : X ∈ matS S) (hY : Y ∈ matS S) : ∀ Z ∈ matS S, opT φ X Y Z ∈ matS S := by sorry
