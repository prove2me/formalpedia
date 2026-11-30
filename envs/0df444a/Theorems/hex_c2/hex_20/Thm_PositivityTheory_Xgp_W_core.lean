-- Prove2me | Theorems.hex_c2.hex_20.Thm_PositivityTheory_Xgp_W_core
-- name    : PositivityTheory.Xgp.W.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:10:13.702199+00:00
-- url     : https://prove2.me/theorems/c2207c7f-00f8-51d5-8ef4-abd62218baf9
-- title:
--   W: core
-- statement:
--   The W construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L46-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L46-L238

import Mathlib
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Definitions.hex_0e.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapSumMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)

theorem PositivityTheory.Xgp.W.core {τ : Ψ} {a b ca cb : Fin N} {k₀ : K} (s : Swp N j a b ca cb) (hk : M.blk (τ, a) = some k₀)
    {z : (Σ k, ι k) → L} (hz : IsPt y z) (c : ∀ k, ι k) (hc : ∀ k, z ⟨k, c k⟩ ≠ 0)
    {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) (hG : M.GoodAt F (mCoordIdeal (basePart M.blk z)))
    (uv : (Σ k, ι k) → Finset (Fin N) → L) (huv : ∀ q I, HasVal M.x (basePart M.blk z) (F.u q I) (uv q I))
    (υv : Fin N → L) (hυ : ∀ i, M.blk (τ, i) = none → HasVal M.x (basePart M.blk z) (F.υ (τ, i)) (υv i)) :
    ∃ (PF : PenFrame y k₀ (vecB M τ a k₀ ca cb) (cFac M τ a) (eDeg M τ a k₀) z c) (H₀ : Matrix (Fin N) (Fin N) L)
      (ev : Fin N → L), IsBlockDiag j H₀ ∧ H₀.det ≠ 0 ∧
      (∀ i k, M.blk (τ, i) = some k → ev i ≠ 0 ∧
        ∀ m, ev i * z ⟨k, m⟩ = ∑ I, uv ⟨k, m⟩ I * minorIJ H₀ I (stepCols N j i)) ∧
      (∀ m, PF.pv m = ∑ I, uv ⟨k₀, m⟩ I * minorIJ H₀ I (stepCols N j a)) ∧
      (∀ m, PF.rv m = ∑ I, uv ⟨k₀, m⟩ I * minorIJ H₀ I (colsB N j a ca cb)) ∧
      PF.sv = muI N j b H₀ * PF.pv (c k₀) ^ 2 * ∏ i, ((if IsProperStep N j i then ev i else υv i) *
        (∏ k', basePart M.blk z ⟨k', F.c k'⟩ ^ M.b (τ, i) k') * chartMono z c (M.dy (τ, i))) ^ xiCoef τ a (τ, i) := by sorry
