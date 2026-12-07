-- Prove2me | Theorems.hex_4c.hex_2b.Thm_Kyprianou_Ch10_Levy_no_negative_jump_all
-- name    : Kyprianou.Ch10.Levy.no_negative_jump_all
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:33:30.965487+00:00
-- url     : https://prove2.me/theorems/4c2b767c-f35a-5a52-a0fc-487df1126bc4
-- title:
--   No negative jumps for the modified process, from the component jump signs
-- statement:
--   Given a decomposition Xgauss + Xlarge + Xsmall, a modification Y that agrees with the sum on a full-measure set and is zero off it, and a left-limit function L for Y, if each component has left limits bounded above by its value on the good set, then for every shifted path the left limit is at most the value at every positive time. This is the combination lemma feeding the no_negative_jump field of PositiveJumpPaths in the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block D), Levy-Khintchine existence.

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.no_negative_jump_all
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Xgauss Xlarge Xsmall Y L : ℝ≥0 → Ω₀ → ℝ}
    {G' : Set Ω₀} (hG'meas : MeasurableSet G') (hG'1 : P G' = 1)
    (hYeq : ∀ ω ∈ G', ∀ t, Y t ω = Xgauss t ω + Xlarge t ω + Xsmall t ω)
    (hYbad : ∀ ω ∈ G'ᶜ, ∀ t, Y t ω = 0)
    (hL : ∀ ω t, 0 < t →
      Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)))
    (hgauss_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xgauss s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hgauss_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xgauss s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xgauss t ω)
    (hlarge_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xlarge s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hlarge_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xlarge s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xlarge t ω)
    (hsmall_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hsmall_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xsmall t ω) :
    ∀ (p : Ω₀ × ℝ) (t : ℝ≥0), 0 < t → p.2 + L t p.1 ≤ p.2 + Y t p.1 := by
  sorry
