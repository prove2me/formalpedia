-- Prove2me | Theorems.hex_4c.hex_71.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_transfer
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:25.543514+00:00
-- url     : https://prove2.me/theorems/4c717b41-8e4c-5227-afd7-e3edca413c03
-- title:
--   Tube Cut: prd transfer
-- statement:
--   The Tube Cut construction uses the prd transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L134-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L134-L151

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_transfer (hAN : LeafActNat) (a6 : DivisorNaturality) {d q : ℕ} [NeZero q] {A' C : Type} [CommRing A'] [CommRing C]
    (IA : Ideal A') (K : Ideal C) (m : A' →+* C) (hm : off C K ≤ Spec.map (CommRingCat.ofHom m) ⁻¹ᵁ off A' IA)
    (cA : Hs q (opn (off A' IA)) (2 * d) d) (cC : Hs q (opn (off C K)) (2 * d) d)
    (hcl : Hs.pull q (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm) _ _ cA = cC)
    (hexc : Exc q (opnMap (Spec.map (CommRingCat.ofHom m)) (off C K) (off A' IA) hm))
    (hpull : ∀ n i : ℤ, Function.Bijective (pull _ (spMap m) (tw q i) n))
    (hC : ∀ n i : ℤ, Function.Bijective fun b : Ht q (sp C) n i => Hs.act q (P := opn (off C K)) b cC)
    (n i : ℤ) : Function.Bijective fun a : Ht q (sp A') n i => Hs.act q (P := opn (off A' IA)) a cA := by sorry
