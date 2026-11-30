-- Prove2me | Theorems.hex_bd.hex_89.Thm_LateralTheory_CohomologicalPurity_LeafLevelPf_elt_eqToHom
-- name    : LateralTheory.CohomologicalPurity.LeafLevelPf.elt_eqToHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:30.444424+00:00
-- url     : https://prove2.me/theorems/bd899848-1824-5e79-864a-e219492ac826
-- title:
--   Leaf Level Pf: elt eq To Hom
-- statement:
--   The Leaf Level Pf construction uses the elt eq To Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L11-L12

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_21.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLevelPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafLevelPf
open LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [SmallCategory J]

theorem LateralTheory.CohomologicalPurity.LeafLevelPf.elt_eqToHom {F : J ⥤ Type} {a b : F.Elements} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by sorry
