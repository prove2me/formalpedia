-- Prove2me | Theorems.hex_6f.hex_08.Thm_LateralTheory_CohomologicalPurity_conA_comp
-- name    : LateralTheory.CohomologicalPurity.conA_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:35.971133+00:00
-- url     : https://prove2.me/theorems/6f084244-6d49-40f1-b33a-c48869c720e1
-- title:
--   Cohomological Purity: con A comp
-- statement:
--   The Cohomological Purity construction uses the con A comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L173-L179

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))

theorem LateralTheory.CohomologicalPurity.conA_comp (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j k : J) (f : j ⟶ k) :
    conA φ I1 I2 D s t he k ≫ (sysA I1 I2 D s).map f.op = conA φ I1 I2 D s t he j := by sorry
