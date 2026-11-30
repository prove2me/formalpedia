-- Prove2me | Theorems.hex_ad.hex_f6.Thm_LateralTheory_E_LeafGlueGenericPf_glued_curve_generic_point_maps_to_function_field
-- name    : LateralTheory.E.LeafGlueGenericPf.glued_curve_generic_point_maps_to_function_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:37.304368+00:00
-- url     : https://prove2.me/theorems/adf68d5d-72ae-5209-9851-1b2772329931
-- title:
--   Leaf Glue Generic Pf: glued curve generic point maps to function field
-- statement:
--   The Leaf Glue Generic Pf construction uses the glued curve generic point maps to function field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueGenericPf.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueGenericPf.lean#L37-L60

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_62.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueGenericPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry.StructureSheaf CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueGenericPf

theorem LateralTheory.E.LeafGlueGenericPf.glued_curve_generic_point_maps_to_function_field : LeafGlueGeneric := by sorry
