-- Prove2me | Theorems.hex_65.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Fan_RadicalConeComparison_mul_le_of_sub_mem_rcone
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison.mul_le_of_sub_mem_rcone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:39:19.477951+00:00
-- url     : https://prove2.me/theorems/65ad9aa0-0b6b-57c2-aa3e-115b296b5bc5
-- title:
--   Radical Cone Comparison: mul le of sub mem rcone
-- statement:
--   The Radical Cone Comparison construction uses the mul le of sub mem rcone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedFormDecompositionBound.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedFormDecompositionBound.lean#L45-L55

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFan
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedGeneratorsStarSubdivisionCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_e2.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdCone
import Definitions.hex_51.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionLinearOnCell
import Definitions.hex_26.hex_b1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedFormDecompositionBound
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_PolFan_StarGens_mul_le_of_sub_mem_rcone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison
variable {O : Type} [CommRing O] {bar : O → O} {X Y : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
  [AddCommGroup Y] [Module O Y] [Module.Finite O Y]
omit [Module O X] [Module.Finite O X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison.mul_le_of_sub_mem_rcone {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} {h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ}
    (hγ : ∀ i, 0 ≤ h (γ i)) {β v : LinearMap.BilinForm ℤ X} {t : ℝ} (hm : toReal β - t • toReal v ∈ rcone γ) :
    t * (h v : ℝ) ≤ h β := by sorry
