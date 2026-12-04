-- Prove2me | Theorems.hex_84.hex_f0.Thm_GlobalTheory_GlueStalk_isDominant_fromSpecStalk_of_isIntegral
-- name    : GlobalTheory.GlueStalk.isDominant_fromSpecStalk_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:50.113772+00:00
-- url     : https://prove2.me/theorems/84f04a36-b94d-5212-b692-60f58492705d
-- title:
--   Glue Stalk: is Dominant from Spec Stalk of is Integral
-- statement:
--   The Glue Stalk construction uses the is Dominant from Spec Stalk of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMorphismOfStalkMaps.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMorphismOfStalkMaps.lean#L10-L18

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMorphismOfStalkMaps
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GlueStalk

theorem GlobalTheory.GlueStalk.isDominant_fromSpecStalk_of_isIntegral (X : Scheme.{0}) [IsIntegral X] (x : X) :
    IsDominant (X.fromSpecStalk x) := by sorry
