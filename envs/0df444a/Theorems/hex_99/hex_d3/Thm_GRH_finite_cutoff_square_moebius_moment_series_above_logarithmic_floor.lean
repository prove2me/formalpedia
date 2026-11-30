-- Prove2me | Theorems.hex_99.hex_d3.Thm_GRH_finite_cutoff_square_moebius_moment_series_above_logarithmic_floor
-- name    : GRH.finite_cutoff_square_moebius_moment_series_above_logarithmic_floor
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-30T02:36:46.348135+00:00
-- url     : https://prove2.me/theorems/99d30102-8e7b-5b3b-989e-efad2e5f1d9d
-- title:
--   Finite square-order Möbius moment series with low logarithmic cutoffs omitted
-- statement:
--   For each fixed modulus, unit residue class and 0<t<1/2, sum the factorial-normalized finite moment maxima over square orders k=j². At each order keep the original upper cutoff exp((k+1)³) and replace the contribution from N with log(N+1)<k/2 by zero. The omitted cutoffs are controlled by the zero-th logarithmic moment and the exponential series.
-- source:
--   A restriction of the Prove2Me finite-cutoff square-order moment problem https://prove2.me/theorems/ef3131b5-c5cb-42f0-a8c5-89ef50c32383 using the uniform-in-residue moment envelope https://prove2.me/theorems/8b972514-c501-41b1-ba0a-fca586e8adc8 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

theorem GRH.finite_cutoff_square_moebius_moment_series_above_logarithmic_floor :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0 < t → t < 1 / 2 →
      Summable (fun j : ℕ =>
        (⨆ n : Fin (⌊Real.exp ((((j ^ 2 : ℕ) : ℝ) + 1) ^ 3)⌋₊ + 1),
          if (↑(j ^ 2 : ℕ) : ℝ) / 2 ≤ Real.log ((n.val : ℝ) + 1)
          then GRH.LogMoments.coefficient q a (j ^ 2) n.val else 0) *
          t ^ (j ^ 2) / ((j ^ 2).factorial : ℝ)) := by sorry
