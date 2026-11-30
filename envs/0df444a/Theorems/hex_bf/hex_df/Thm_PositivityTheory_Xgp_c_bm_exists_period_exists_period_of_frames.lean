-- Prove2me | Theorems.hex_bf.hex_df.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_period_of_frames
-- name    : PositivityTheory.Xgp.c_bm_exists_period.exists_period_of_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:33:38.702573+00:00
-- url     : https://prove2.me/theorems/bfdf4688-36a7-5231-acfc-dd603cd57a7c
-- title:
--   c bm exists period: exists period of frames
-- statement:
--   The c bm exists period construction uses the exists period of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L193-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L193-L350

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_d7.hex_a3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory.PeriodChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_period.exists_period_of_frames {D : Datum H} {p q n : ℕ} {ty : Fin g → (E →+* ℂ)} (hty : IsTypeFn H p q ty)
    {B : Set (Fin n → ℂ)} (hB : IsOpen B) {u₀ : Fin n → ℂ} (hu₀ : u₀ ∈ B)
    {P : (Fin n → ℂ) → (D.La →+ (Fin g → ℂ))} (hP : IsHolPeriods D ty B P) {s : E →+* ℂ}
    (hs : s (H.rt : E) = H.rt0) {W : Fin (p + q) → (Fin n → ℂ) → Fin g → ℂ} (hW : ∀ k, DifferentiableOn ℂ (W k) B)
    (hWo : ∀ u ∈ B, ∀ a i, ty i ≠ ComplexEmbedding.conjugate s → W (omEmb p q a) u i = 0)
    (hWw : ∀ u ∈ B, ∀ a i, ty i ≠ s → W (wEmb p q a) u i = 0) {G : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (hG : ∀ u ∈ B, (G u).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm (G u) z z).re) ∧
      ∀ x y, (hermForm (G u) (P u x) (P u y)).im = D.EF x y)
    {Γ : (Fin n → ℂ) → Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hΓ : ∀ u ∈ B, Γ u = Matrix.of fun i j => (Real.pi : ℂ) * hermForm (G u) (W j u) (W i u)) (h0 : (Γ u₀).PosDef) :
    ∃ (B' : Set (Fin n → ℂ)) (Pi : (Fin n → ℂ) → Matrix (Fin (p + q)) (Fin (p + q)) ℂ), IsOpen B' ∧ u₀ ∈ B' ∧
      B' ⊆ B ∧ HolM B' Pi ∧ (∀ u ∈ B', IsPeriodGram p (Pi u) (blockG (Γ u))) ∧
      ∀ v, (∀ a b : Fin (p + q), p + q - p ≤ (a : ℕ) → (b : ℕ) < p + q - p → ((Pi u₀)⁻¹ * dM Pi u₀ v) a b = 0) →
        ∀ α β : Matrix (Fin g) (Fin g) ℂ,
          (∀ x, fderiv ℂ (fun u => P u x) u₀ v = α *ᵥ P u₀ x + β *ᵥ star (P u₀ x)) →
          (∀ i k, ty i ≠ ty k → α i k = 0) → (∀ i k, ty i ≠ ComplexEmbedding.conjugate (ty k) → β i k = 0) →
          ∀ i k, ty i = s → β i k = 0 := by sorry
