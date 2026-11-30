-- Prove2me | Theorems.hex_b7.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_gen_mem
-- name    : LateralTheory.CohomologicalPurity.TubeCut.gen_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:13.718285+00:00
-- url     : https://prove2.me/theorems/b7555695-31f2-4870-a2a2-7c6a73c27a84
-- title:
--   Tube Cut: gen mem
-- statement:
--   The Tube Cut construction uses the gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L76-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L76-L100

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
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
variable {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) (X : Scheme.{0}) (c : ∀ j, D.obj j ⟶ X)
  (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.TubeCut.gen_mem (hcov : ∀ x : X, ∃ j, x ∈ Set.range (c j)) [∀ j, IsOpenImmersion (c j)]
    {T : Scheme.{0}} (g : T ⟶ X) :
    imSv ((chainsP R).map (aug _ hc)) 0
      (ModuleCat.freeMk (ULift.up g) : (((chainsP R).obj (disc.obj (yoneda.obj X))).X 0).obj (op T)) ∈
      Scheme.etaleTopology T := by sorry
