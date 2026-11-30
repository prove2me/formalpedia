-- Prove2me | Theorems.hex_6a.hex_cb.Thm_LateralTheory_E_LeafPairFPPf_toR_incl
-- name    : LateralTheory.E.LeafPairFPPf.toR_incl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:46.122637+00:00
-- url     : https://prove2.me/theorems/6acb29bd-ac82-5f70-b8a0-86619b60f606
-- title:
--   Leaf Pair FPPf: to R incl
-- statement:
--   The Leaf Pair FPPf construction uses the to R incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairFPPf.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairFPPf.lean#L9-L12

import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Definitions.hex_e9.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairFPPf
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
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairFPPf

theorem LateralTheory.E.LeafPairFPPf.toR_incl {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (h : R ≤ R') :
    toR R' ≫ incl h = toR R := by sorry
