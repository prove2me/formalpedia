-- Prove2me | Theorems.hex_be.hex_7f.Thm_LateralTheory_E_LeafLocalExtendPf_specMap_comp_fromSpecStalkOfMem
-- name    : LateralTheory.E.LeafLocalExtendPf.specMap_comp_fromSpecStalkOfMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:27.377395+00:00
-- url     : https://prove2.me/theorems/be7f248b-60fb-5bb1-8a96-5fd0bcd76a6a
-- title:
--   Leaf Local Extend Pf: spec Map comp from Spec Stalk Of Mem
-- statement:
--   The Leaf Local Extend Pf construction uses the spec Map comp from Spec Stalk Of Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L8-L14

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_1f.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocalExtendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocalExtendPf

theorem LateralTheory.E.LeafLocalExtendPf.specMap_comp_fromSpecStalkOfMem {C : Scheme.{0}} (U : C.Opens) {x y : C} (h : x ⤳ y)
    (hyU : y ∈ U) (hxU : x ∈ U) :
    Spec.map (C.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem y hyU =
      U.fromSpecStalkOfMem x hxU := by sorry
