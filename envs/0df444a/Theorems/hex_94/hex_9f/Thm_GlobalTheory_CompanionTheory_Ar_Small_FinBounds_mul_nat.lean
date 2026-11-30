-- Prove2me | Theorems.hex_94.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Small_FinBounds_mul_nat
-- name    : GlobalTheory.CompanionTheory.Ar.Small.FinBounds.mul_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:04:49.712581+00:00
-- url     : https://prove2.me/theorems/949f585e-d3d0-52d8-9935-2fd1cdffa416
-- title:
--   Fin Bounds: mul nat
-- statement:
--   The Fin Bounds construction uses the mul nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L31-L40

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.FinBounds.mul_nat {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {I : Type} [Fintype I] {w : I → Ω} {a₁ a' aτ aσ : K → ℤ} {τ σ : Ω}
    {q m₁ m₂ : ℕ} {u : MRing ι} {p : ℕ} [Fact p.Prime] {e a b : ℝ}
    (h : FinBounds y w a₁ a' aτ aσ τ σ q m₁ m₂ u p e a b) (t : ℕ) :
    FinBounds y w a₁ a' aτ aσ τ σ (q * t) (m₁ * t) (m₂ * t) u p e a b := by sorry
