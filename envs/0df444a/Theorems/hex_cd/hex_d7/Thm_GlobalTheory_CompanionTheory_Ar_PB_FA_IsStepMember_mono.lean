-- Prove2me | Theorems.hex_cd.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_IsStepMember_mono
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FA.IsStepMember.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:49.908634+00:00
-- url     : https://prove2.me/theorems/cdd78137-e1b2-5c56-989a-1e52bd005c40
-- title:
--   Is Step Member: mono
-- statement:
--   The Is Step Member construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelAnalyticDataExists.lean#L216-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelAnalyticDataExists.lean#L216-L228

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Definitions.hex_71.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlatWeightExtends
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMapStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Definitions.hex_77.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBundleMetricLineStatement
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_f8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingWeightRegFamilyTransport
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
import Definitions.hex_43.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NotMemMcPtsTop
import Definitions.hex_b1.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightDescendsOfSameOrbit
import Definitions.hex_d1.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsSmoothHermPullHerm
import Definitions.hex_e1.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MCoordIdealCompLeImageZ
import Definitions.hex_26.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExists
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
open scoped ContDiff

theorem GlobalTheory.CompanionTheory.Ar.PB.FA.IsStepMember.mono {M : FlagModel y Ψ N j} {n e : ℕ} {BM : BaseMetric M n}
    {R : AnLogRes (mCoordIdeal y) ⊤ e} {pr : R.X → BM.Rb.X} {hp : HoloMap R.A BM.Rb.A pr} {p : Ψ × Fin N}
    {ph : R.X → ℝ} {phT : ℝ → R.X → ℝ} {line : ℝ → HermLine ι} {C₅ C t₀ D₅ D T : ℝ}
    (m₁ : ∀ th ph C₅ C₅', C₅ ≤ C₅' → IsSingWeight R.A (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) th ph C₅ →
      IsSingWeight R.A (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) th ph C₅')
    (m₂ : ∀ th ph phT C t₀ C' t₀', |C| ≤ C' → 0 < t₀' → t₀' ≤ t₀ → t₀' ≤ Real.exp (-1) →
      IsRegFamily R.A (potOf R (fsHerm ι fun _ => 1)) (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) th ph phT C t₀ →
      IsPotential R.A th →
      IsRegFamily R.A (potOf R (fsHerm ι fun _ => 1)) (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) th ph phT C' t₀')
    (h : IsStepMember BM R pr hp p ph phT line C₅ C t₀) (h₅ : C₅ ≤ D₅) (hD : |C| ≤ D) (hT0 : 0 < T) (hT : T ≤ t₀)
    (hT1 : T ≤ Real.exp (-1)) : IsStepMember BM R pr hp p ph phT line D₅ D T := by sorry
