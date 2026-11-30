-- Prove2me | Theorems.hex_be.hex_ba.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7
-- name    : P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:25.822901+00:00
-- url     : https://prove2.me/theorems/beba6b32-471b-53c6-a627-c788a82c8336
-- title:
--   P2 M Lateral Theory Cohomological Purity Thom Rep Pt off Eq symm   91674e96ebc7: P2 M Lateral Theory Cohomological Purity Thom Rep Pt off Eq symm   91674e96ebc7
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Thom Rep Pt off Eq symm   91674e96ebc7 construction uses the P2 M Lateral Theory Cohomological Purity Thom Rep Pt off Eq symm   91674e96ebc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L87-L89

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

theorem P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7 (U : Scheme.{0}) (B : Type) [CommRing B] {ι : Type} (S : ι → B) (J : Ideal B)
    (hJ : J = Ideal.span (Set.range S)) φ :
    (offEq U B S J hJ).symm φ ≫ (off B J).ι = specEq U B φ.1 := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«RepPt».«offEq_symm_ι» := P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7
