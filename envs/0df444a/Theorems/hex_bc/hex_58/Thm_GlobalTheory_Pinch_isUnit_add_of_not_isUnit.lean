-- Prove2me | Theorems.hex_bc.hex_58.Thm_GlobalTheory_Pinch_isUnit_add_of_not_isUnit
-- name    : GlobalTheory.Pinch.isUnit_add_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:56:37.241717+00:00
-- url     : https://prove2.me/theorems/bc584504-2b34-5d2f-a3f2-c14fce2686ef
-- title:
--   Pinch: is Unit add of not is Unit
-- statement:
--   The Pinch construction uses the is Unit add of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLocalSectionFamilyUnitAtFinitePoints.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLocalSectionFamilyUnitAtFinitePoints.lean#L16-L24

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionFamilyZero
import Definitions.hex_9d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLocalSectionFamilyUnitAtFinitePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pinch

theorem GlobalTheory.Pinch.isUnit_add_of_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R] {u m : R}
    (hu : IsUnit u) (hm : ¬ IsUnit m) : IsUnit (u + m) := by sorry
