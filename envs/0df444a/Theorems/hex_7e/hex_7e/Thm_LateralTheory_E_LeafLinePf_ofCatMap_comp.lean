-- Prove2me | Theorems.hex_7e.hex_7e.Thm_LateralTheory_E_LeafLinePf_ofCatMap_comp
-- name    : LateralTheory.E.LeafLinePf.ofCatMap_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:26.861391+00:00
-- url     : https://prove2.me/theorems/7e7ea2c3-46af-526d-928b-2b85d24d66c1
-- title:
--   Leaf Line Pf: of Cat Map comp
-- statement:
--   The Leaf Line Pf construction uses the of Cat Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L46-L47

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf

theorem LateralTheory.E.LeafLinePf.ofCatMap_comp {C D F : CommRingCat.{0} ⥤ Cat.{0,0}} (α : C ⟶ D) (β : D ⟶ F) :
    ofCatMap α ≫ ofCatMap β = ofCatMap (α ≫ β) := by sorry
