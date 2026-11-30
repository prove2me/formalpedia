-- Prove2me | Theorems.hex_9c.hex_bf.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_sq
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LocBasePf.sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:17.006654+00:00
-- url     : https://prove2.me/theorems/9cbf7cea-355d-53a3-8f80-0b49512b9ad6
-- title:
--   Loc Base Pf: sq
-- statement:
--   The Loc Base Pf construction uses the sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L46-L50

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_67.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocBasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.LocBasePf
variable {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ X)
  (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) {Y : Scheme.{0}} (g : Y ⟶ X)

theorem LateralTheory.CohomologicalPurity.TubeCut.LocBasePf.sq : (hocF J).map (α D c hc g) ≫ aug _ hc = aug _ (hc' D c hc g) ≫ sch.map g := by sorry
