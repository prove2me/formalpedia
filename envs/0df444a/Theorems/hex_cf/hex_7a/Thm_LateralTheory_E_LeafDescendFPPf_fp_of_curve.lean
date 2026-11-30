-- Prove2me | Theorems.hex_cf.hex_7a.Thm_LateralTheory_E_LeafDescendFPPf_fp_of_curve
-- name    : LateralTheory.E.LeafDescendFPPf.fp_of_curve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:56:35.472458+00:00
-- url     : https://prove2.me/theorems/cf7a7a27-315c-5b87-8323-82e292978245
-- title:
--   Leaf Descend FPPf: fp of curve
-- statement:
--   The Leaf Descend FPPf construction uses the fp of curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendFPPf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendFPPf.lean#L11-L15

import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescendFPPf

theorem LateralTheory.E.LeafDescendFPPf.fp_of_curve {Ω : Type} [Field Ω] {C : Scheme.{0}} {c : C ⟶ Sp Ω} (h : IsCurve c) : FP c := by sorry
