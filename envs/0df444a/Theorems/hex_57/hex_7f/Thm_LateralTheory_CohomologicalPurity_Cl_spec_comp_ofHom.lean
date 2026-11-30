-- Prove2me | Theorems.hex_57.hex_7f.Thm_LateralTheory_CohomologicalPurity_Cl_spec_comp_ofHom
-- name    : LateralTheory.CohomologicalPurity.Cl.spec_comp_ofHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:12.085144+00:00
-- url     : https://prove2.me/theorems/577f4bdb-3378-5f7d-b189-d929fdce2fa1
-- title:
--   Cl: spec comp of Hom
-- statement:
--   The Cl construction uses the spec comp of Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPf.lean#L17-L19

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.spec_comp_ofHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom (g.comp f)) = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by sorry
