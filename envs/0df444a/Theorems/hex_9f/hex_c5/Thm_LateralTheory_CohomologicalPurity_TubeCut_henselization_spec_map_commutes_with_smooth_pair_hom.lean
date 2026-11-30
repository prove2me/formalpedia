-- Prove2me | Theorems.hex_9f.hex_c5.Thm_LateralTheory_CohomologicalPurity_TubeCut_henselization_spec_map_commutes_with_smooth_pair_hom
-- name    : LateralTheory.CohomologicalPurity.TubeCut.henselization_spec_map_commutes_with_smooth_pair_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:39.124198+00:00
-- url     : https://prove2.me/theorems/9fc56be8-f863-402b-b10b-3caffa6a6bdb
-- title:
--   Tube Cut: henselization spec map commutes with smooth pair hom
-- statement:
--   The Tube Cut construction uses the henselization spec map commutes with smooth pair hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRefinePf.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRefinePf.lean#L42-L48

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_b4.hex_1b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRefinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.TubeCut.henselization_spec_map_commutes_with_smooth_pair_hom (H : Hens) {P' P : SP d} (φ : P'.Hom P) (V : P.X.affineOpens) (V' : P'.X.affineOpens)
    (h : V'.1 ≤ φ.f ⁻¹ᵁ V.1) :
    Spec.map (CommRingCat.ofHom (H.map (φ.f.appLE V.1 V'.1 h).hom (idl φ V V' h))) ≫ hensTo H P V =
      hensTo H P' V' ≫ φ.f := by sorry
