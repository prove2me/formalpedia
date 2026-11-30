-- Prove2me | Theorems.hex_af.hex_fa.Thm_LateralTheory_CohomologicalPurity_contS_exc
-- name    : LateralTheory.CohomologicalPurity.contS_exc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:43.58328+00:00
-- url     : https://prove2.me/theorems/affa278a-58a1-5212-a2c3-81376ca0ad9f
-- title:
--   Cohomological Purity: cont S exc
-- statement:
--   The Cohomological Purity construction uses the cont S exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L8-L21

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

theorem LateralTheory.CohomologicalPurity.contS_exc (q : ℕ) {J : Type} [SmallCategory J] (FA FB : Jᵒᵖ ⥤ Arrow Spc) (PA PB : Arrow Spc)
    (cA : ∀ j, PA ⟶ FA.obj (op j)) (cB : ∀ j, PB ⟶ FB.obj (op j)) (e : FA ⟶ FB) (e0 : PA ⟶ PB)
    (he : ∀ j, cA j ≫ e.app (op j) = e0 ≫ cB j) (hE : ∀ j, Exc q (e.app (op j))) (hE0 : Exc q e0) (n i : ℤ)
    (hS : ContS q FA PA cA n i) : ContS q FB PB cB n i := by sorry
