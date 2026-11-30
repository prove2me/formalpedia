-- Prove2me | Theorems.hex_ab.hex_51.Thm_LateralTheory_E_LeafStalkSmoothClosedPf_coheight_le_topDim
-- name    : LateralTheory.E.LeafStalkSmoothClosedPf.coheight_le_topDim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:57:40.473103+00:00
-- url     : https://prove2.me/theorems/ab514621-27fb-5c28-9e0f-3ad3d478f62e
-- title:
--   Leaf Stalk Smooth Closed Pf: coheight le top Dim
-- statement:
--   The Leaf Stalk Smooth Closed Pf construction uses the coheight le top Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L9-L14

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf

theorem LateralTheory.E.LeafStalkSmoothClosedPf.coheight_le_topDim {X : Scheme.{0}} (x : X) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by sorry
