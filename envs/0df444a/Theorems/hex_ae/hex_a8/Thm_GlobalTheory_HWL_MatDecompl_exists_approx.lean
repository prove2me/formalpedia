-- Prove2me | Theorems.hex_ae.hex_a8.Thm_GlobalTheory_HWL_MatDecompl_exists_approx
-- name    : GlobalTheory.HWL.MatDecompl.exists_approx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:36:29.553157+00:00
-- url     : https://prove2.me/theorems/aea83f97-9ac4-576e-9fb2-c2aba7b64b29
-- title:
--   Mat Decompl: exists approx
-- statement:
--   The Mat Decompl construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L152-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L152-L158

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
omit [DecidableEq n]

theorem GlobalTheory.HWL.MatDecompl.exists_approx {φ : R →+* R} {D : Subring R} {hD : ∀ x ∈ D, φ x ∈ D} {m : ℕ}
    {X : Matrix n n R} (h : ∀ i j, ∃ u ∈ perfSub φ D hD, Near ι p t m (X i j - u)) :
    ∃ (N : ℕ) (u : Matrix n n R), (∀ i j, (φ ^ N) (u i j) ∈ D) ∧ NearM ι p t m (X - u) := by sorry
