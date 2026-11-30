-- Prove2me | Theorems.hex_67.hex_38.Thm_LateralTheory_E_LeafTw0TwFreePf_aug_map
-- name    : LateralTheory.E.LeafTw0TwFreePf.aug_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:38.994505+00:00
-- url     : https://prove2.me/theorems/6738dea9-796c-4393-a4e1-0d13f39921b8
-- title:
--   Leaf Tw0 Tw Free Pf: aug map
-- statement:
--   The Leaf Tw0 Tw Free Pf construction uses the aug map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L20-L24

import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Definitions.hex_46.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0TwFreeOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0TwFreePf

theorem LateralTheory.E.LeafTw0TwFreePf.aug_map (q : ℕ) (A B : CommRingCat.{0}) (g : A ⟶ B) (ζ : Prim q A) :
    aug q B (((twF q 0).map g).hom (Submodule.Quotient.mk (Finsupp.single ζ 1))) = 1 := by sorry
