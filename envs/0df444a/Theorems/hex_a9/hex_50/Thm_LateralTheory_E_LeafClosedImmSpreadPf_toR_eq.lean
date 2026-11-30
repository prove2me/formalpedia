-- Prove2me | Theorems.hex_a9.hex_50.Thm_LateralTheory_E_LeafClosedImmSpreadPf_toR_eq
-- name    : LateralTheory.E.LeafClosedImmSpreadPf.toR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:11:49.922131+00:00
-- url     : https://prove2.me/theorems/a950b0a3-348d-5997-8056-034932e9814b
-- title:
--   Leaf Closed Imm Spread Pf: to R eq
-- statement:
--   The Leaf Closed Imm Spread Pf construction uses the to R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedImmSpreadPf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedImmSpreadPf.lean#L17-L18

import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
import Definitions.hex_a2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsClosedImmersionDescendsToSubring
import Definitions.hex_45.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedImmSpreadPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafSpreadSeparatedPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedImmSpreadPf

theorem LateralTheory.E.LeafClosedImmSpreadPf.toR_eq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) :
    (ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap R.toSubring.subtype : Sp Ω ⟶ Sp R) = toR R := by sorry
