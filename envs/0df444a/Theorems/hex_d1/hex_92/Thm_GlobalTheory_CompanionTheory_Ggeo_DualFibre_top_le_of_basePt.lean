-- Prove2me | Theorems.hex_d1.hex_92.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_top_le_of_basePt
-- name    : GlobalTheory.CompanionTheory.Ggeo.DualFibre.top_le_of_basePt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:17.362559+00:00
-- url     : https://prove2.me/theorems/d192fea3-9fa6-5d3c-b143-b85fec08c6dc
-- title:
--   Dual Fibre: top le of base Pt
-- statement:
--   The Dual Fibre construction uses the top le of base Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L93-L98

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
variable {A : Over (Sp ℂ)}

theorem GlobalTheory.CompanionTheory.Ggeo.DualFibre.top_le_of_basePt (v : epsR ℂ ⟶ A) (U : A.left.Opens) (h : ⊤ ≤ (basePt v).left ⁻¹ᵁ U) :
    ⊤ ≤ v.left ⁻¹ᵁ U := by sorry
