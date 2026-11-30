-- Prove2me | Theorems.hex_7b.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Small_hasInputs_of_data
-- name    : GlobalTheory.CompanionTheory.Ar.Small.hasInputs_of_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:03.487817+00:00
-- url     : https://prove2.me/theorems/7b912ca7-23b1-5f27-b64b-b08f2b03e0c4
-- title:
--   Small: has Inputs of data
-- statement:
--   The Small construction uses the has Inputs of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L54-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L54-L140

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

theorem GlobalTheory.CompanionTheory.Ar.Small.hasInputs_of_data : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (R : RootModel Ψ N) (Λ : ℝ) (G : GenModel R Λ) (lam nu : Wt Ψ N) (n' n₀ : Option (Ψ × Fin N) → ℤ) (q₀ μ k : ℕ) (a₁ aτ aσ : R.K → ℤ) (τ σ ε : R.Ω) (u : MRing R.ι) (S : Finset ℕ) (e a b c : ℕ → ℝ) (A P R₀ cinf cc C s₀ : ℝ) (κ : (G.F →+* ℂ) → ℝ) (h₁ h' hτ hσ ρ : ((Σ k, R.ι k) → ℂ) → ℝ), 0 < q₀ → 0 < μ → (∀ j, (n' j : ℝ) = R.coef lam 0 j) → (∀ j, (n₀ j : ℝ) = q₀ * R.coef nu (-1) j) → (∀ x, ((8 * μ : ℕ) : ℤ) * a₁ x = ((8 * μ : ℕ) : ℤ) * (combLine (R.line 1) n').a x + ((3 * μ : ℕ) : ℤ) * aτ x + k * aσ x) → τ ≠ 0 → σ ≠ 0 → ε ≠ 0 → ε ∈ chartLatNm R.y (combLine (R.line 1) n₀).a 1 → IsFormOff (mCoordIdeal R.y) u → (∀ p ∈ S, p.Prime) → (∀ p, 0 ≤ c p) → (∀ p, p ∉ S → c p = 0) → (∀ p : ℕ, p.Prime → (((8 * μ : ℕ) : ℝ) * (e p + a p) + k * b p) * Real.log p ≤ ((8 * μ : ℕ) : ℝ) * c p) → (∀ (p : ℕ) [Fact p.Prime], FinBounds R.y G.w a₁ (combLine (R.line 1) n').a aτ aσ τ σ (8 * μ) (3 * μ) k u p (e p) (a p) (b p)) → (∀ sg, κ (NumberField.ComplexEmbedding.conjugate sg) = κ sg) → (∀ sg : G.F →+* ℂ, ∀ z ∈ mcPts (mCoordIdeal R.y), LiesOver R.y sg z → aeval z u ≠ 0 → 0 < h₁ z ∧ 0 < h' z ∧ 0 < hτ z ∧ 0 < hσ z ∧ h₁ z ^ (8 * μ) = h' z ^ (8 * μ) * hτ z ^ (3 * μ) * hσ z ^ k ∧ (∀ v : G.I → ℂ, (∀ i, HasVal R.y a₁ (G.w i) z (v i)) → v ≠ 0 ∧ Real.exp (-(A + 3 * ρ z) / 2) * h₁ z ≤ G.L.h fun x => v x.2) ∧ ValLe R.y aτ τ z (Real.exp (4 * (2 * P - ρ z) + R₀) * hτ z) ∧ ValLe R.y aσ σ z (Real.exp (κ sg) * hσ z)) → 0 ≤ C → 0 < s₀ → (∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z ∈ mcPts (mCoordIdeal R.y), aeval z u ≠ 0 → ∀ x : ℂ, HasVal R.y (combLine (R.line 1) n₀).a ε z x → x ≠ 0 → s / q₀ * Real.log ‖x‖ + R.weight (scale s) (lam - s • nu) s z ≤ C * s + Real.log (h' z)) → ((8 * μ : ℕ) : ℝ) * (A / 2 + 3 * P) + ((3 * μ : ℕ) : ℝ) * R₀ + k * embMean κ ≤ ((8 * μ : ℕ) : ℝ) * cinf → ∑ p ∈ S, c p + cinf ≤ cc → G.HasInputs (fun s => lam - s • nu) cc := by sorry
