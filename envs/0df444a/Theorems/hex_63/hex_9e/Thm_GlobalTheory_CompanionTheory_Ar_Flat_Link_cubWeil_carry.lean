-- Prove2me | Theorems.hex_63.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Link_cubWeil_carry
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Link.cubWeil_carry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T01:04:52.724821+00:00
-- url     : https://prove2.me/theorems/639ea903-7359-5489-86f4-4f78ea0d51b1
-- title:
--   Link: cub Weil carry
-- statement:
--   The Link construction uses the cub Weil carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLogPeriodFamily.lean#L224-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLogPeriodFamily.lean#L224-L244

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_53.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FamilyUniformisationOfAbelianSchemeLaws
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_93.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocallyStatement
import Definitions.hex_e5.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeDiscreteFreeStatement
import Definitions.hex_15.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuationStatement
import Definitions.hex_2e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodSetClosedStatement
import Definitions.hex_b4.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeSpansStatement
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSectionEqOfConnectedStatement
import Definitions.hex_10.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPeriodsFiniteQuotientStatement
import Definitions.hex_92.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMatrixStatement
import Definitions.hex_99.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeOnPuncturedDiscStatement
import Definitions.hex_0c.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTail
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLogPeriodFamily
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Link
open GroundTheory.Heights₂.Heights.Regular
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Link.cubWeil_carry {R : Type} [CommRing R] {t : SAB H (Sp R)} {g n : ℕ} {M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)}
    {ρ : ℝ} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (e : FamExp t.G M (Metric.ball 0 ρ) ψ) (hρ : 0 < ρ) (N : ℕ) (hN : 0 < N)
    (s s' : (Fin n → ℂ) → (Fin g → ℂ)) (hs : DifferentiableOn ℂ s (Metric.ball 0 ρ))
    (hs' : DifferentiableOn ℂ s' (Metric.ball 0 ρ)) (hp : ∀ b ∈ Metric.ball (0 : Fin n → ℂ) ρ, s b ∈ e.per b)
    (hp' : ∀ b ∈ Metric.ball (0 : Fin n → ℂ) ρ, s' b ∈ e.per b) (ζ : ℂˣ)
    (h0 : GlobalTheory.UU.CubWeil t.cub N (e.ex 0 ((N : ℂ)⁻¹ • s 0)) (e.ex 0 ((N : ℂ)⁻¹ • s' 0)) (unitOn ζ)) :
    ∀ b ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      GlobalTheory.UU.CubWeil t.cub N (e.ex b ((N : ℂ)⁻¹ • s b)) (e.ex b ((N : ℂ)⁻¹ • s' b)) (unitOn ζ) := by sorry
