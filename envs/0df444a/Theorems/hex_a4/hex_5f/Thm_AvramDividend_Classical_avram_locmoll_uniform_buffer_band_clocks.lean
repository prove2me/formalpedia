-- Prove2me | Theorems.hex_a4.hex_5f.Thm_AvramDividend_Classical_avram_locmoll_uniform_buffer_band_clocks
-- name    : AvramDividend.Classical.avram_locmoll_uniform_buffer_band_clocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:23.266746+00:00
-- url     : https://prove2.me/theorems/a45f3443-cb24-4140-af99-97bcc4315098
-- title:
--   Bounded reserve-band localisation exhausts a uniformly positive stopped prefix
-- statement:
--   When the postpayment reserve has a deterministic positive lower bound before a bounded stopping time, expanding the upper bands gives bounded stopping clocks eventually equal to that stopping time on every path.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; stopped strategy and positive-reserve translation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_buffer_band_clocks
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (H : ℝ≥0) (τ : Ω → ℝ≥0) (hτle : ∀ ω, τ ω ≤ H)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (δ : ℝ) (hδ : 0 < δ) (hδx : δ < x)
    (hfloor : ∀ ω t, t < τ ω → δ ≤ x+X.X t ω-rightLimit D t ω) :
    ∃ (R : ℕ → ℝ) (θ : ℕ → Ω → ℝ≥0),
      (∀ k, x < R k) ∧ (∀ k ω, θ k ω ≤ τ ω) ∧
      (∀ k ω t, t < θ k ω → x+X.X t ω-rightLimit D t ω ∈ Icc δ (R k)) ∧
      (∀ k, IsStoppingTime 𝓕.rightCont (fun ω => (θ k ω : WithTop ℝ≥0))) ∧
      (∀ ω, ∀ᶠ k in atTop, θ k ω = τ ω) := by sorry
