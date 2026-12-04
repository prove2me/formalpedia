-- Prove2me | Theorems.hex_c8.hex_72.Thm_PositivityTheory_Xgp_c_unif_exists_holo_flags
-- name    : PositivityTheory.Xgp.c_unif.exists_holo_flags
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:02:50.110462+00:00
-- url     : https://prove2.me/theorems/c872749a-c2c0-55b4-bb5d-7e72e7ab4710
-- title:
--   c unif: exists holo flags
-- statement:
--   The c unif construction uses the exists holo flags property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticAtFlagPt.lean#L71-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticAtFlagPt.lean#L71-L144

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
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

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

theorem PositivityTheory.Xgp.c_unif.exists_holo_flags (hp : HoloMap A BM.Rb.A pr) {W : Set X} (hW : IsOpen W) {z : X → (Σ k, ι k) → ℂ}
    (hz : ∀ q, A.HoloOn W fun x => z x q) (hm : ∀ x ∈ W, z x ∈ mcPts (mCoordIdeal y))
    (hb : ∀ x ∈ W, SameOrbit (basePart M.blk (z x)) (BM.Rb.lift (pr x) (pr x))) {l : Fin BM.q}
    (hl : ∀ x ∈ W, pr x ∈ BM.O l) {x₀ : X} (hx₀ : x₀ ∈ W) :
    ∃ W' : Set X, IsOpen W' ∧ x₀ ∈ W' ∧ W' ⊆ W ∧ ∃ (h₀ : Ψ → Matrix (Fin N) (Fin N) ℂ)
      (L : Ψ → X → Matrix (Fin N) (Fin N) ℂ), (∀ τ, IsBlockDiag j (h₀ τ) ∧ (h₀ τ).det ≠ 0) ∧
      (∀ τ a b, A.HoloOn W' fun x => L τ x a b) ∧ (∀ τ x, IsBlockDiag j (L τ x) ∧ IsLowerUni (L τ x)) ∧
      ∀ x ∈ W', SameOrbit (z x) (FC.flagPt M (BM.F l) (FC.bvec BM l (pr x)) fun τ => h₀ τ * L τ x) := by sorry
