-- Prove2me | Theorems.hex_54.hex_0f.Thm_GlobalTheory_retract_flat_of_finite
-- name    : GlobalTheory.retract_flat_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:46.611253+00:00
-- url     : https://prove2.me/theorems/540f0d1b-0994-5c18-b0ab-8bd064e80a55
-- title:
--   Global Theory: retract flat of finite
-- statement:
--   The Global Theory construction uses the retract flat of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfFiniteRetractOfFiniteFlat.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfFiniteRetractOfFiniteFlat.lean#L21-L54

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveSwapOfTrivAxes
import Definitions.hex_5b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjRestrictSnd
import Definitions.hex_d8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfFiniteRetractOfFiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.AbDual GlobalTheory.CechPic GlobalTheory.DualCon
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.retract_flat_of_finite (R : Type) [CommRing R] (H K : Over (Sp R)) (s : H ⟶ K) (r : K ⟶ H)
    (hsr : s ≫ r = 𝟙 H) (hH : IsFinite H.hom) (hK : IsFinite K.hom) (hKf : Flat K.hom) :
    Flat H.hom := by sorry
