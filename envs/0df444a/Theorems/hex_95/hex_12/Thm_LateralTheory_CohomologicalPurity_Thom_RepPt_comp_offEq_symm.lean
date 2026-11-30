-- Prove2me | Theorems.hex_95.hex_12.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_comp_offEq_symm
-- name    : LateralTheory.CohomologicalPurity.Thom.RepPt.comp_offEq_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:05.006479+00:00
-- url     : https://prove2.me/theorems/95120b7b-e636-4181-b68e-7945acbf4259
-- title:
--   Rep Pt: comp off Eq symm
-- statement:
--   The Rep Pt construction uses the comp off Eq symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L91-L94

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

theorem LateralTheory.CohomologicalPurity.Thom.RepPt.comp_offEq_symm {V U : Scheme.{0}} (f : V ⟶ U) (B : Type) [CommRing B] {ι : Type} (S : ι → B) (J : Ideal B)
    (hJ : J = Ideal.span (Set.range S)) φ ψ (h : ψ.1 = φ.1 ≫ f.appTop) :
    f ≫ (offEq U B S J hJ).symm φ = (offEq V B S J hJ).symm ψ := by sorry
