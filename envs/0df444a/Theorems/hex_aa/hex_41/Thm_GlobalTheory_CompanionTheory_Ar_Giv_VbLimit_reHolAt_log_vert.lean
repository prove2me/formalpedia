-- Prove2me | Theorems.hex_aa.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_reHolAt_log_vert
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.reHolAt_log_vert
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:33:28.0091+00:00
-- url     : https://prove2.me/theorems/aa41a6b7-420f-57d0-8e6a-def81481e1bd
-- title:
--   Vb Limit: re Hol At log vert
-- statement:
--   The Vb Limit construction uses the re Hol At log vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/StokesLimitStatementHolds.lean#L164-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/StokesLimitStatementHolds.lean#L164-L180

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.reHolAt_log_vert (D : ComponentData II Ψ K ι Ω E) {p' : ℕ} (hp : p' ∈ D.S) {M : XModel D}
    {U : Set M.Xc} {s : M.Xc → (Σ k, ι k) → ℂ} (hU : IsOpen U) (hs : IsSecOn M U s) {y₀ : M.Xc}
    (hy : y₀ ∈ U) : ReHolAt M.atlas (fun y => Real.log (D.vertFactor p' (s y))) y₀ := by sorry
