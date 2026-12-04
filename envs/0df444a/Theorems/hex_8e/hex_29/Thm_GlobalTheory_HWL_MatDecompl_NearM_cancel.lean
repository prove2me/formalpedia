-- Prove2me | Theorems.hex_8e.hex_29.Thm_GlobalTheory_HWL_MatDecompl_NearM_cancel
-- name    : GlobalTheory.HWL.MatDecompl.NearM.cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:37:21.153618+00:00
-- url     : https://prove2.me/theorems/8e29ae8d-f444-5659-bd60-d6ff364fbc7a
-- title:
--   Near M: cancel
-- statement:
--   The Near M construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L50-L51

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel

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
omit [Fintype n] [DecidableEq n]

theorem GlobalTheory.HWL.MatDecompl.NearM.cancel (ht : IsUnit t) {m k : ℕ} {X : Matrix n n R}
    (hX : NearM ι p t (k + m) (t ^ k • X)) : NearM ι p t m X := by sorry
