-- Prove2me | Theorems.hex_99.hex_97.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_specEq_comp_Spec
-- name    : LateralTheory.CohomologicalPurity.Thom.RepPt.specEq_comp_Spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:21.335239+00:00
-- url     : https://prove2.me/theorems/99972f74-1cd4-5380-ad4c-a38458aaaab1
-- title:
--   Rep Pt: spec Eq comp Spec
-- statement:
--   The Rep Pt construction uses the spec Eq comp Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L34-L39

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.RepPt

theorem LateralTheory.CohomologicalPurity.Thom.RepPt.specEq_comp_Spec (U : Scheme.{0}) {B C : Type} [CommRing B] [CommRing C]
    (ψ : CommRingCat.of B ⟶ CommRingCat.of C) (φ : CommRingCat.of C ⟶ Γ(U, ⊤)) :
    specEq U C φ ≫ Spec.map ψ = specEq U B (ψ ≫ φ) := by sorry
