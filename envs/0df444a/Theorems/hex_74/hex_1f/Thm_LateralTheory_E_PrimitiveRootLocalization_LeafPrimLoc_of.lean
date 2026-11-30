-- Prove2me | Theorems.hex_74.hex_1f.Thm_LateralTheory_E_PrimitiveRootLocalization_LeafPrimLoc_of
-- name    : LateralTheory.E.PrimitiveRootLocalization.LeafPrimLoc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:32.185855+00:00
-- url     : https://prove2.me/theorems/741f52e6-d8bf-5526-8a0a-465178a07fb4
-- title:
--   Primitive Root Localization: Leaf Prim Loc of
-- statement:
--   The Primitive Root Localization construction uses the Leaf Prim Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L70-L87

import Definitions.hex_8e.hex_89.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneLocPf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_1b.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_PrimitiveRootLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PrimitiveRootLocalization

theorem LateralTheory.E.PrimitiveRootLocalization.LeafPrimLoc_of : LateralTheory.E.LeafOneLocPf.LeafPrimLoc := by sorry
