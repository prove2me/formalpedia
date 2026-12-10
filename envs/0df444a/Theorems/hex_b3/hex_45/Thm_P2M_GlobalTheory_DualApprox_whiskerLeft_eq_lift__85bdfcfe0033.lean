-- Prove2me | Theorems.hex_b3.hex_45.Thm_P2M_GlobalTheory_DualApprox_whiskerLeft_eq_lift__85bdfcfe0033
-- name    : P2M_GlobalTheory_DualApprox_whiskerLeft_eq_lift__85bdfcfe0033
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:25:16.323081+00:00
-- url     : https://prove2.me/theorems/b34586e3-fc22-5b51-83f8-e965099575fc
-- title:
--   P2 M Global Theory Dual Approx whisker Left eq lift  85bdfcfe0033: P2 M Global Theory Dual Approx whisker Left eq lift  85bdfcfe0033
-- statement:
--   The P2 M Global Theory Dual Approx whisker Left eq lift  85bdfcfe0033 construction uses the P2 M Global Theory Dual Approx whisker Left eq lift  85bdfcfe0033 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeAdditiveLineBundleFamilyAffine.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeAdditiveLineBundleFamilyAffine.lean#L119-L120

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffine
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualApprox
open GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C]

theorem P2M_GlobalTheory_DualApprox_whiskerLeft_eq_lift__85bdfcfe0033 {X Y Z : Over (Sp R)} (g : Y ⟶ Z) : X ◁ g = lift (fst X Y) (snd X Y ≫ g) := by sorry

alias «GlobalTheory».«DualApprox».«whiskerLeft_eq_lift'» := P2M_GlobalTheory_DualApprox_whiskerLeft_eq_lift__85bdfcfe0033
