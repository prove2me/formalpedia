-- Prove2me | Theorems.hex_77.hex_81.Thm_GlobalTheory_CrysEval_coeff_iotaP
-- name    : GlobalTheory.CrysEval.coeff_iotaP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:56.97624+00:00
-- url     : https://prove2.me/theorems/7781caba-8f91-56a2-90d8-c6b51ceaa304
-- title:
--   Crys Eval: coeff iota P
-- statement:
--   The Crys Eval construction uses the coeff iota P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomExtDense.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomExtDense.lean#L171-L175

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
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] (t : Wq l a →ₐ[ℤ_[l]] O)

theorem GlobalTheory.CrysEval.coeff_iotaP (b : Bp l a) (τ : ZMod a) (i n : ℕ) :
    coeff n (coeff i (iotaP K t b τ)) = embK K t τ ((b.coeff i).coeff n) := by sorry
