-- Prove2me | Theorems.hex_9b.hex_19.Thm_GlobalTheory_HWL_MatDecompl_exists_pole
-- name    : GlobalTheory.HWL.MatDecompl.exists_pole
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:33.83524+00:00
-- url     : https://prove2.me/theorems/9b19e152-4dd9-5c85-a397-6dfe941769d5
-- title:
--   Mat Decompl: exists pole
-- statement:
--   The Mat Decompl construction uses the exists pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L72-L81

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

theorem GlobalTheory.HWL.MatDecompl.exists_pole {τ : A} (hτ : ι τ = t) (X : Matrix n n R)
    (h : ∀ i j, ∃ k, Near ι p t 0 (t ^ k * X i j)) :
    ∃ K, ∀ K' ≥ K, NearM ι p t 0 (t ^ K' • X) := by sorry
