-- Prove2me | Theorems.hex_9c.hex_3b.Thm_LateralTheory_E_LeafSmoothOfNormalPf_stalk_smooth_all
-- name    : LateralTheory.E.LeafSmoothOfNormalPf.stalk_smooth_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:06.205442+00:00
-- url     : https://prove2.me/theorems/9c3b41cc-fa90-5296-84e7-33a990341a46
-- title:
--   Leaf Smooth Of Normal Pf: stalk smooth all
-- statement:
--   The Leaf Smooth Of Normal Pf construction uses the stalk smooth all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L20-L27

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSmoothOfNormalPf

theorem LateralTheory.E.LeafSmoothOfNormalPf.stalk_smooth_all (hA : LeafStalkSmoothClosed) (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}}
    (c : C ⟶ Sp Ω) (hC : IsIntegral C) (hc : LocallyOfFiniteType c)
    (hn : ∀ y : C, IsIntegrallyClosed (C.presheaf.stalk y)) (hd : topologicalKrullDim C = 1) (y : C) :
    (c.stalkMap y).hom.FormallySmooth := by sorry
