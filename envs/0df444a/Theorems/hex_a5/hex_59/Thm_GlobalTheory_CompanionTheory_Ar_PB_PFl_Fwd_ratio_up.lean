-- Prove2me | Theorems.hex_a5.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_ratio_up
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.ratio_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:43.757803+00:00
-- url     : https://prove2.me/theorems/a559fde0-ebb6-5eb2-9041-7c2e92069d18
-- title:
--   Fwd: ratio up
-- statement:
--   The Fwd construction uses the ratio up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockMapFrameRestrictionRegular.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockMapFrameRestrictionRegular.lean#L80-L89

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegular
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
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.ratio_up {κ : Kk → K} {v : (Σ k, ιk k) → Σ k, ι k} (hb : IsBlockMap κ v) {z : (Σ k, ιk k) → ℂ} {k₁ : Kk}
    {m c : ι (κ k₁)} (hy : y ⟨κ k₁, c⟩ ≠ 0) (hz : upV v z ⟨κ k₁, c⟩ ≠ 0) :
    IsValueAt (y ∘ v) (y ⟨κ k₁, m⟩ / y ⟨κ k₁, c⟩) z (upV v z ⟨κ k₁, m⟩ / upV v z ⟨κ k₁, c⟩) := by sorry
