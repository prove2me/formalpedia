-- Prove2me | Theorems.hex_a2.hex_db.Thm_Loeffen2008_Bridges_safeGridCash
-- name    : Loeffen2008.Bridges.safeGridCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:10.167203+00:00
-- url     : https://prove2.me/theorems/a2dbc039-7e83-580f-bd4c-f4d89f35503c
-- title:
--   Strictly pre-ruin cash is approximated from below on safe grid paths
-- statement:
--   On a bounded reserve path, the live-grid mask equals the strict survival condition. Exact Stieltjes masses on the chronological grid then bound the delayed positive-time cash from below.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem Loeffen2008.Bridges.safeGridCash {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ B : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (u : ℕ → ℝ≥0) (n : ℕ) (hu : Monotone u) (hu0 : u 0 = 0)
    (h : ℝ) (hmesh : ∀ i < n, (u (i+1) : ℝ) ≤ (u i : ℝ)+h)
    (hsafe : ∀ t ≤ u n, x+δ+X.X t ω ≤ B)
    (α : ℝ≥0∞) (W : ℝ → ℝ≥0∞) (hW : Antitone W) :
    α*(∫⁻ s in {s | 0 < s ∧ s ≤ (u n : ℝ) ∧ ENNReal.ofReal (s+h) < ruinTime X x D ω},
      W (s+h) ∂(dividendMeasure D ω)) ≤
      ∑ i ∈ Finset.range n,
        if (∀ j ≤ i+1, (u j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u j) ω ≤ B) then
          W (u (i+1) : ℝ)*(α*ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω)) else 0 := by sorry
