-- Prove2me | Theorems.hex_65.hex_bc.Thm_LateralTheory_E_LeafMapFPPf2_stages
-- name    : LateralTheory.E.LeafMapFPPf2.stages
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:35.483477+00:00
-- url     : https://prove2.me/theorems/65bc591b-bdf1-5238-bc56-4d970f2e741d
-- title:
--   Leaf Map FPPf2: stages
-- statement:
--   The Leaf Map FPPf2 construction uses the stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L16-L32

import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf LateralTheory.E.LeafMapFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf2

theorem LateralTheory.E.LeafMapFPPf2.stages : LeafStagesFP := by sorry
