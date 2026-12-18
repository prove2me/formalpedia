-- Prove2me | Theorems.hex_b8.hex_31.Thm_GlobalTheory_UCanon_injective_of_flat_of_isDomain
-- name    : GlobalTheory.UCanon.injective_of_flat_of_isDomain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:12:32.479251+00:00
-- url     : https://prove2.me/theorems/b831b1d7-deff-50b4-afc9-07f3edd12331
-- title:
--   UCanon: injective of flat of is Domain
-- statement:
--   The UCanon construction uses the injective of flat of is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalFamilyThroughDegeneratingFamily.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalFamilyThroughDegeneratingFamily.lean#L17-L26

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_5f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOnOpenOfSpecialisesToClassifiedStatement
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFamilyFromRegularBaseCoordinatesStatement
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricChartRingFactorisationLocalHomStatement
import Definitions.hex_a9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegeneratingFamilyDataFromBaseAlgClosedResidueStatement
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalFamilyThroughDegeneratingFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon

theorem GlobalTheory.UCanon.injective_of_flat_of_isDomain {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [Nontrivial R] (ψ : A →+* R)
    (h : ψ.Flat) : Function.Injective ψ := by sorry
