-- Prove2me | Theorems.hex_81.hex_8d.Thm_LateralTheory_E_LeafGlueTwoPfFP_pushout_finitePresentation_of_quasiSeparated
-- name    : LateralTheory.E.LeafGlueTwoPfFP.pushout_finitePresentation_of_quasiSeparated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:10:21.194011+00:00
-- url     : https://prove2.me/theorems/818dfbc7-7705-53ad-88be-fd8db63f3986
-- title:
--   Leaf Glue Two Pf FP: pushout finite Presentation of quasi Separated
-- statement:
--   The Leaf Glue Two Pf FP construction uses the pushout finite Presentation of quasi Separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfFP.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfFP.lean#L13-L46

import Definitions.hex_c7.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPf
import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafGlueTwoPf GlobalTheory.GlueModels
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPfFP
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.LeafGlueTwoPfFP.pushout_finitePresentation_of_quasiSeparated (hQ : LeafPushoutQS) : LeafPushoutFP := by sorry
