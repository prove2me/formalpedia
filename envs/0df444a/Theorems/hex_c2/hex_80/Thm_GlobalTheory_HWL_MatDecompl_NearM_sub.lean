-- Prove2me | Theorems.hex_c2.hex_80.Thm_GlobalTheory_HWL_MatDecompl_NearM_sub
-- name    : GlobalTheory.HWL.MatDecompl.NearM.sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:36:56.764439+00:00
-- url     : https://prove2.me/theorems/c280c8ab-2c43-563f-b92f-3709563dcb72
-- title:
--   Near M: sub
-- statement:
--   The Near M construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L30-L31

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub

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

theorem GlobalTheory.HWL.MatDecompl.NearM.sub {m : ℕ} {X Y : Matrix n n R} (hX : NearM ι p t m X) (hY : NearM ι p t m Y) :
    NearM ι p t m (X - Y) := by sorry
