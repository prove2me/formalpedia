-- Prove2me | Theorems.hex_51.hex_b7.Thm_GlobalTheory_RedPhiProof_ringHom_eq_of_agree
-- name    : GlobalTheory.RedPhiProof.ringHom_eq_of_agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:27.16291+00:00
-- url     : https://prove2.me/theorems/51b74583-92be-52b1-a830-8ab693fe2de3
-- title:
--   Red Phi Proof: ring Hom eq of agree
-- statement:
--   The Red Phi Proof construction uses the ring Hom eq of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReductionCyclotomicEndoEqFrobeniusLaurent.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReductionCyclotomicEndoEqFrobeniusLaurent.lean#L9-L37

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_db.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurent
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
open GlobalTheory GlobalTheory.RedPhiProof

theorem GlobalTheory.RedPhiProof.ringHom_eq_of_agree {O k : Type} [CommRing O] [CommRing k] (f g : O⟦X⟧ →+* k⟦X⟧)
    (hC : ∀ c : O, f (PowerSeries.C c) = g (PowerSeries.C c))
    (hX : f PowerSeries.X = g PowerSeries.X) (hd : PowerSeries.X ∣ f PowerSeries.X) (a : O⟦X⟧) :
    f a = g a := by sorry
