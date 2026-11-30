-- Prove2me | Theorems.hex_51.hex_56.Thm_LateralTheory_E_LeafHIPf_over_eq
-- name    : LateralTheory.E.LeafHIPf.over_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:18.124693+00:00
-- url     : https://prove2.me/theorems/5156b9c7-5ef3-5d2e-b87d-2a15352eed56
-- title:
--   Leaf HIPf: over eq
-- statement:
--   The Leaf HIPf construction uses the over eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L32-L44

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf

theorem LateralTheory.E.LeafHIPf.over_eq (A : Type) [CommRing A] :
    (𝔸(Fin 1; Spec (CommRingCat.of A)) ↘ Spec (CommRingCat.of A)) =
      ((AffineSpace.SpecIso (Fin 1) (CommRingCat.of A)).hom ≫
        Spec.map (CommRingCat.ofHom (polyEquiv A).symm.toRingEquiv.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by sorry
