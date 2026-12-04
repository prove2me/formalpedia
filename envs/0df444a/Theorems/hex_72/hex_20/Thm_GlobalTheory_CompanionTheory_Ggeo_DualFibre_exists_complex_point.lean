-- Prove2me | Theorems.hex_72.hex_20.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_exists_complex_point
-- name    : GlobalTheory.CompanionTheory.Ggeo.DualFibre.exists_complex_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:14.009695+00:00
-- url     : https://prove2.me/theorems/72200723-09ce-590d-b2d0-1fd383b34a2e
-- title:
--   Dual Fibre: exists complex point
-- statement:
--   The Dual Fibre construction uses the exists complex point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L16-L19

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre

theorem GlobalTheory.CompanionTheory.Ggeo.DualFibre.exists_complex_point (A : Over (Sp ℂ)) [LocallyOfFiniteType A.hom] (V : A.left.Opens)
    (hV : (V : Set A.left).Nonempty) : ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ A, ⊤ ≤ x.left ⁻¹ᵁ V := by sorry
