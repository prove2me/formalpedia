-- Prove2me | Theorems.hex_7c.hex_28.Thm_LateralTheory_E_LeafSmoothOfNormalPf_smooth_of_stalks
-- name    : LateralTheory.E.LeafSmoothOfNormalPf.smooth_of_stalks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:33.211072+00:00
-- url     : https://prove2.me/theorems/7c289e55-d54d-50f6-bd06-c54bbd300e09
-- title:
--   Leaf Smooth Of Normal Pf: smooth of stalks
-- statement:
--   The Leaf Smooth Of Normal Pf construction uses the smooth of stalks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L15-L18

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

theorem LateralTheory.E.LeafSmoothOfNormalPf.smooth_of_stalks (Ω : Type) [Field Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω) [LocallyOfFiniteType c]
    (h : ∀ y : C, (c.stalkMap y).hom.FormallySmooth) : Smooth c := by sorry
