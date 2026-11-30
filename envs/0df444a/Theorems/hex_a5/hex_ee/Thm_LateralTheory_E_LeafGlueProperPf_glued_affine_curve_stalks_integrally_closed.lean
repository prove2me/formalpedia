-- Prove2me | Theorems.hex_a5.hex_ee.Thm_LateralTheory_E_LeafGlueProperPf_glued_affine_curve_stalks_integrally_closed
-- name    : LateralTheory.E.LeafGlueProperPf.glued_affine_curve_stalks_integrally_closed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:13:30.89013+00:00
-- url     : https://prove2.me/theorems/a5ee9875-4ee8-5e8b-9f6a-1ff0898719a0
-- title:
--   Leaf Glue Proper Pf: glued affine curve stalks integrally closed
-- statement:
--   The Leaf Glue Proper Pf construction uses the glued affine curve stalks integrally closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L88-L94

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf

theorem LateralTheory.E.LeafGlueProperPf.glued_affine_curve_stalks_integrally_closed : LeafGlueNormal := by sorry
