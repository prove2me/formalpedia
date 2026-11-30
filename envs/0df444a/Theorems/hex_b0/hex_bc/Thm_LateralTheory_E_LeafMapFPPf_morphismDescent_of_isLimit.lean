-- Prove2me | Theorems.hex_b0.hex_bc.Thm_LateralTheory_E_LeafMapFPPf_morphismDescent_of_isLimit
-- name    : LateralTheory.E.LeafMapFPPf.morphismDescent_of_isLimit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:10:18.845558+00:00
-- url     : https://prove2.me/theorems/b0bcf147-ebfb-5405-b5a6-4a7afe8bed83
-- title:
--   Leaf Map FPPf: morphism Descent of is Limit
-- statement:
--   The Leaf Map FPPf construction uses the morphism Descent of is Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapFPPf.lean#L81-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapFPPf.lean#L81-L109

import Definitions.hex_e9.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairFPPf
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf

theorem LateralTheory.E.LeafMapFPPf.morphismDescent_of_isLimit (hL : LeafLimFP) (hI : LeafStagesFP) : LeafMapFP := by sorry
