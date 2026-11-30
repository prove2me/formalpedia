-- Prove2me | Theorems.hex_9e.hex_17.Thm_LateralTheory_CohomologicalPurity_LeafLevelPf_bij
-- name    : LateralTheory.CohomologicalPurity.LeafLevelPf.bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:29.272819+00:00
-- url     : https://prove2.me/theorems/9e172c42-8324-59e6-bfe4-476072278c6c
-- title:
--   Leaf Level Pf: bij
-- statement:
--   The Leaf Level Pf construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L28-L46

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

theorem LateralTheory.CohomologicalPurity.LeafLevelPf.bij (D : J ⥤ PSh) (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) :
    Function.Bijective (Cofan.mk (((hoc D).obj n).obj U) (fun σ => ((evaluation _ _).obj U).map (inj D n σ)) :
      Cofan fun σ : Fin (n.unop.len + 1) ⥤ J => ((evaluation _ _).obj U).obj (D.obj (σ.obj 0))).cofanTypes.fromSigma := by sorry
