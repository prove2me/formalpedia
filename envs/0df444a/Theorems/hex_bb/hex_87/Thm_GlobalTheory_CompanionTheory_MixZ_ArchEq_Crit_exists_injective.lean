-- Prove2me | Theorems.hex_bb.hex_87.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_exists_injective
-- name    : GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit.exists_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:28.181401+00:00
-- url     : https://prove2.me/theorems/bb87f646-ce64-5815-936f-18d9ad3f895c
-- title:
--   Crit: exists injective
-- statement:
--   The Crit construction uses the exists injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BadProjectionLocusNull.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BadProjectionLocusNull.lean#L33-L57

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_8b.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionaryStatement
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_25.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbitStatement
import Definitions.hex_4a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbitStatement
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DehomogenizedEvalEqRatioStatement
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_b1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BadProjectionLocusNull
import Theorems.hex_9d.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_exists_injective_67792887b40a
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit
open Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.PtsSheetOnlyNull
open ReciprocityTheory.ChartRestriction.G.Geo (MRing fibreFinite sameOrbit_of_segre mem_mcPts_of_sameOrbit)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}

theorem GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit.exists_injective (hC : CriticalFibreInfinite.Statement) {P : Ideal (MRing ι)}
    (hP : ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1))
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} (hΨ : IsGoodProj P Ψ)
    {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {V : Set (Fin e → ℂ)} (hV : IsOpen V) (hVne : V.Nonempty)
    (hγ : ∀ y ∈ V, DifferentiableAt ℂ γ y ∧ γ y ∈ mcPts P)
    (horb : ∀ y ∈ V, ∀ y' ∈ V, SameOrbit (γ y) (γ y') → y = y')
    (h0 : ∀ y ∈ V, Ψ (segre (γ y)) 0 ≠ 0) :
    ∃ y ∈ V, Function.Injective (fderiv ℂ (fun y' => ratio (Ψ (segre (γ y')))) y) := by sorry
