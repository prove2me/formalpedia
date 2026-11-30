-- Prove2me | Theorems.hex_6d.hex_ff.Thm_LateralTheory_E_LeafNormalModelPf_LeafNormalModel_of
-- name    : LateralTheory.E.LeafNormalModelPf.LeafNormalModel_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:45.985854+00:00
-- url     : https://prove2.me/theorems/6dffde5b-c6c2-4ba0-a64e-9e40d731e08c
-- title:
--   Leaf Normal Model Pf: Leaf Normal Model of
-- statement:
--   The Leaf Normal Model Pf construction uses the Leaf Normal Model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L170-L180

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafNormalModelPf

theorem LateralTheory.E.LeafNormalModelPf.LeafNormalModel_of (hA : LeafIntClosureAlg) (hC : LeafGlueProper) :
    LateralTheory.E.LeafModelCurveCut.ExistsNormalProperCurveModel := by sorry
