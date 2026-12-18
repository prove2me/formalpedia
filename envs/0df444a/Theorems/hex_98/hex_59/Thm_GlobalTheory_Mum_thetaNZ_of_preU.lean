-- Prove2me | Theorems.hex_98.hex_59.Thm_GlobalTheory_Mum_thetaNZ_of_preU
-- name    : GlobalTheory.Mum.thetaNZ_of_preU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:18.816591+00:00
-- url     : https://prove2.me/theorems/98598236-a14c-5fc7-95e6-743e2e4d7011
-- title:
--   Mum: theta NZ of pre U
-- statement:
--   The Mum construction uses the theta NZ of pre U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreUniformisedFibrewiseNonvanishingSection.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreUniformisedFibrewiseNonvanishingSection.lean#L19-L25

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_ed.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRComparisonPreUniformisedStatement
import Definitions.hex_8c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientDataOfNonzeroSectionStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfExpansionDvdStatement
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNonzeroLocusOfWeightZeroExpansionStatement
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisedFibrewiseNonvanishingSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.thetaNZ_of_preU : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegPre R) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (U : GlobalTheory.UU.PreU (maximalIdeal R) D A G), EvenOn U.P → GlobalTheory.LN.ThetaNZ G U.P.L.L := by sorry
