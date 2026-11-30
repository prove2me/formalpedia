-- Prove2me | Theorems.hex_a1.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_prod_part
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.prod_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:38.056885+00:00
-- url     : https://prove2.me/theorems/a1e40f4d-ddb4-53c7-8f32-bd35879ef7bf
-- title:
--   Move: prod part
-- statement:
--   The Move construction uses the prod part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L377-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L377-L383

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.prod_part (x : Fin N → ℤ) {B₁ B₂ e : Fin N → ℂ} {t : ℂ} (ht : t ≠ 0) (h : ∀ i, B₁ i = B₂ i * e i)
    (h2 : ∀ i, B₂ i ≠ 0) (he : ∀ i, e i ≠ 0) :
    Real.log ‖t * ∏ i, B₁ i ^ x i‖ = Real.log ‖t * ∏ i, B₂ i ^ x i‖ + ∑ i, (x i : ℝ) * Real.log ‖e i‖ := by sorry
