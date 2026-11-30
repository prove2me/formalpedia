-- Prove2me | Theorems.hex_78.hex_97.Thm_AvramDividend_Classical_avram_locmoll_finite_cap_clip_candidate
-- name    : AvramDividend.Classical.avram_locmoll_finite_cap_clip_candidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:04:48.671073+00:00
-- url     : https://prove2.me/theorems/78971b58-99e0-5ccb-a09b-6861e305f6af
-- title:
--   Finite-cap candidate clipped smoothly with uniformly bounded upper-strip generator error
-- statement:
--   A finite-cap HJB candidate admits a globally monotone positive-interior C2 clipped extension preserving the dividend secant inequality. Below the cap its payoff error is at most the remaining increase of the excess above the unit slope. Its discounted generator is nonpositive below the threshold and uniformly bounded above elsewhere.
-- source:
--   Combines the proved smooth excess clipping, concave generator comparison and positive-part generator bound; supporting 46ab1baa-0902-40ab-a949-c107350c775b.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_finite_cap_clip_candidate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (w : ℝ → ℝ) (c b : ℝ)
    (hc : 0 < c) (hb : c/2 ≤ b) (hbc : b < c)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w (Ioo 0 c))
    (hw_gen : ∀ y ∈ Ioo (0:ℝ) c,
      X.GeneratorIntegrable w y ∧ X.generator w y-q*w y ≤ 0)
    (hw_grad : ∀ y ∈ Ioo (0:ℝ) c, 1 ≤ deriv w y)
    (K : ℝ) (hK : 0 ≤ K)
    (hl : ∀ y : ℝ, c/2 ≤ y → X.GeneratorIntegrable (fun t => max 0 t) y ∧
      X.generator (fun t => max 0 t) y-q*max 0 y ≤ K) :
    ∃ V : ℝ → ℝ, ContDiffOn ℝ 2 V (Ioi 0) ∧ Monotone V ∧
      (∀ y, 0 ≤ V y) ∧ (∀ y < 0, V y = 0) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v-u ≤ V v-V u) ∧
      (∀ y : ℝ, y ≤ c → V y ≤ w y ∧ w y-V y ≤ w c-c-(w b-b)) ∧
      (∀ y : ℝ, 0 < y → X.GeneratorIntegrable V y ∧
        X.generator V y-q*V y ≤ if y ≤ b then 0 else K) := by sorry
