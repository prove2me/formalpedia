-- Prove2me | Theorems.hex_99.hex_df.Thm_GlobalTheory_IdemVanish_dvd_of_one_tmul_eq_zero
-- name    : GlobalTheory.IdemVanish.dvd_of_one_tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:08:00.306786+00:00
-- url     : https://prove2.me/theorems/99df6014-8e9f-5a52-a77c-af5922550e60
-- title:
--   Idem Vanish: dvd of one tmul eq zero
-- statement:
--   The Idem Vanish construction uses the dvd of one tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentWittTiltEqZeroOfResidueZero.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentWittTiltEqZeroOfResidueZero.lean#L10-L33

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_d6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open GlobalTheory GlobalTheory.IdemVanish

theorem GlobalTheory.IdemVanish.dvd_of_one_tmul_eq_zero {O k R : Type} [CommRing O] [CommRing k] [CommRing R]
    [Algebra O k] [Algebra O R] (lam : O) (hs : Function.Surjective (algebraMap O k))
    (hk : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x) (x : R)
    (hx : ((1 : k) ⊗ₜ[O] x : k ⊗[O] R) = 0) : algebraMap O R lam ∣ x := by sorry
