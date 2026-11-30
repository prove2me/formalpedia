-- Prove2me | Theorems.hex_57.hex_1c.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_free_hom_ext
-- name    : LateralTheory.E.ChernCocycleExistenceAndUniqueness.free_hom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:51.226637+00:00
-- url     : https://prove2.me/theorems/571cf71f-44fb-50b8-ac0f-e730d08def16
-- title:
--   Chern Cocycle Existence And Uniqueness: free hom ext
-- statement:
--   The Chern Cocycle Existence And Uniqueness construction uses the free hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L13-L21

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleExistenceAndUniqueness
open LateralTheory.E.CupProductRingLaws
variable {R : Type} [CommRing R]

theorem LateralTheory.E.ChernCocycleExistenceAndUniqueness.free_hom_ext {P : PSh} {F : Shv R} (f g : (free R).obj P ⟶ F)
    (h : ∀ U x, (f.hom.app (op U)).hom (freeGen R P U x) = (g.hom.app (op U)).hom (freeGen R P U x)) : f = g := by sorry
