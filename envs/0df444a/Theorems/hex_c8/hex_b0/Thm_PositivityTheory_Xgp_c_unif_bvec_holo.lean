-- Prove2me | Theorems.hex_c8.hex_b0.Thm_PositivityTheory_Xgp_c_unif_bvec_holo
-- name    : PositivityTheory.Xgp.c_unif.bvec_holo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T04:03:00.42216+00:00
-- url     : https://prove2.me/theorems/c8b0c52c-e6dc-5e5f-b89c-e85a048fa570
-- title:
--   c unif: bvec holo
-- statement:
--   The c unif construction uses the bvec holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticAtFlagPt.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticAtFlagPt.lean#L36-L45

import Mathlib
import Definitions.hex_59.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsHoloOnOfGerm
import Definitions.hex_ef.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameLUMinorValue
import Definitions.hex_e9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockLUFactorizationStatement
import Definitions.hex_d3.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameMinorValueFormulaStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_0e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFlagPointInOrbitStatement
import Definitions.hex_b2.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointTriangularChangeOrbitStatement
import Definitions.hex_9a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorPropertiesStatement
import Definitions.hex_6b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
import Definitions.hex_90.hex_7b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtFlagPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n : ℕ}
variable (BM : BaseMetric M n) {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {pr : X → BM.Rb.X}

theorem PositivityTheory.Xgp.c_unif.bvec_holo (hp : HoloMap A BM.Rb.A pr) {W : Set X} (hW : IsOpen W) {l : Fin BM.q}
    (hl : ∀ x ∈ W, pr x ∈ BM.O l) :
    (∀ q, A.HoloOn W fun x => FC.bvec BM l (pr x) q) ∧
      ∀ s : M.Ω, (∀ b ∈ BM.O l, RegAt M.x (mCoordIdeal (FC.bvec BM l b)) s) →
        A.HoloOn W fun x => valAt M.x s (FC.bvec BM l (pr x)) := by sorry
