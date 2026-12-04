-- Prove2me | Theorems.hex_c1.hex_6e.Thm_GlobalTheory_PrincipalModRadical_surjective_of_finite
-- name    : GlobalTheory.PrincipalModRadical.surjective_of_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:01.11331+00:00
-- url     : https://prove2.me/theorems/c16eaeb5-b3db-5314-9a55-27b81ca03ff5
-- title:
--   Principal Mod Radical: surjective of finite
-- statement:
--   The Principal Mod Radical construction uses the surjective of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalOfPrincipalMod.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalOfPrincipalMod.lean#L19-L29

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LamIsoOfDoublingPullbackEqDiagonalSq
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteClosedSubschemeRepresentsKernelAmple
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfPrincipalMod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PrincipalModRadical
open GlobalTheory.CechPic GlobalTheory.LamOfDouble

theorem GlobalTheory.PrincipalModRadical.surjective_of_finite {R A : Type} [CommRing R] [CommRing A] (J : Ideal R) (hJ : J ≤ Ideal.jacobson ⊥)
    (φ : R →+* A) (hφ : φ.Finite) (h : ∀ a, ∃ r, a - φ r ∈ J.map φ) : Function.Surjective φ := by sorry
