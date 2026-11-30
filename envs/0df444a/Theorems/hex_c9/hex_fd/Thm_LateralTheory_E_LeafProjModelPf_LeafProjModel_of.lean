-- Prove2me | Theorems.hex_c9.hex_fd.Thm_LateralTheory_E_LeafProjModelPf_LeafProjModel_of
-- name    : LateralTheory.E.LeafProjModelPf.LeafProjModel_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:35.476391+00:00
-- url     : https://prove2.me/theorems/c9fd8936-dd8f-5ca8-93e1-064580fec12e
-- title:
--   Leaf Proj Model Pf: Leaf Proj Model of
-- statement:
--   The Leaf Proj Model Pf construction uses the Leaf Proj Model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPf.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPf.lean#L47-L54

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPf

theorem LateralTheory.E.LeafProjModelPf.LeafProjModel_of (h1 : LeafQProjImm) : LateralTheory.E.LeafCloseBCut.LeafProjModel := by sorry
