-- Prove2me | Theorems.hex_b9.hex_a0.Thm_P2M_GlobalTheory_CrysEval_approx___24d3de8eafcb
-- name    : P2M_GlobalTheory_CrysEval_approx___24d3de8eafcb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:57.049859+00:00
-- url     : https://prove2.me/theorems/b9a04d20-3952-5136-82e3-c4f7b29ff432
-- title:
--   P2 M Global Theory Crys Eval approx   24d3de8eafcb: P2 M Global Theory Crys Eval approx   24d3de8eafcb
-- statement:
--   The P2 M Global Theory Crys Eval approx   24d3de8eafcb construction uses the P2 M Global Theory Crys Eval approx   24d3de8eafcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomExtDense.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomExtDense.lean#L39-L40

import Mathlib
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_77.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFactorialBound
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {B P R : Type} [CommRing B] [CommRing P] [CommRing R] (l : ℕ) (ι : B →+* P) (f : B →+* R)
variable {l ι f}

theorem P2M_GlobalTheory_CrysEval_approx___24d3de8eafcb (b : B) (r : ℕ) : Approx l ι f (ι b) r (f b) := by sorry

alias «GlobalTheory».«CrysEval».«approx_ι» := P2M_GlobalTheory_CrysEval_approx___24d3de8eafcb
