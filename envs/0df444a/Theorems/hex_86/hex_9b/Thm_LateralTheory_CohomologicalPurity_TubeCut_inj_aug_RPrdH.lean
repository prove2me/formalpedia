-- Prove2me | Theorems.hex_86.hex_9b.Thm_LateralTheory_CohomologicalPurity_TubeCut_inj_aug_RPrdH
-- name    : LateralTheory.CohomologicalPurity.TubeCut.inj_aug_RPrdH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:33.367452+00:00
-- url     : https://prove2.me/theorems/869b53f8-f5dd-5092-85cd-38d710a77057
-- title:
--   Tube Cut: inj aug RPrd H
-- statement:
--   The Tube Cut construction uses the inj aug RPrd H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdHocPfX.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdHocPfX.lean#L37-L41

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_6f.hex_1f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdHocPfX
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

theorem LateralTheory.CohomologicalPurity.TubeCut.inj_aug_RPrdH {J : Type} [SmallCategory J] (D : J ⥤ PSh) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ yoneda.obj X)
    (hc : Coc D c) (N : SimplexCategoryᵒᵖ) (σ : Fin (N.unop.len + 1) ⥤ J) :
    inj D N σ ≫ ((aug c hc).app N : (hoc D).obj N ⟶ yoneda.obj X) = c (σ.obj 0) := by sorry
