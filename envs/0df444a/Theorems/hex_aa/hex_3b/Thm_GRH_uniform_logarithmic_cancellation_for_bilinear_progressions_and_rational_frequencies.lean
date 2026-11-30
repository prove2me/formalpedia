-- Prove2me | Theorems.hex_aa.hex_3b.Thm_GRH_uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies
-- name    : GRH.uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:17:48.683354+00:00
-- url     : https://prove2.me/theorems/aa3b3c96-5a87-49b4-a4a5-340b9b0c1c22
-- title:
--   Uniform logarithmic cancellation for the centered bilinear sum and its rational Fourier sums
-- statement:
--   One absolute C works for every positive q, residue a and cutoff N. The centered Möbius bilinear sum has absolute value at most min(2N/q+1, C N/L(N)). Its nonnegative centering correction is bounded by min(N/q, C N/L(N)²). At every rational frequency b/q the ordinary and signed Möbius Fourier sums have norm at most C q N/L(N). In particular the centered bilinear sum divided by N tends to zero uniformly in both modulus and residue.
-- source:
--   All-moduli estimates for the centered Möbius sum in https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and the rational-frequency input in https://prove2.me/theorems/3c4c709a-0ebf-5c49-8c21-108fcef7e8b6 . Write L(N)=1+log(N+1). Pointwise fiber identity https://prove2.me/submissions/dc0048dc-5648-4712-8b8c-07d527bc5d09 and Fourier grouping https://prove2.me/submissions/fce99dad-3a58-411e-96c6-57fd5088a0df .

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

theorem GRH.uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies : ∃ C : ℝ, 0≤C ∧
    (∀ (q : ℕ) [NeZero q] (N : ℕ), 0 ≤ correction q N ∧
      correction q N ≤ min ((N:ℝ)/q) (C*(N:ℝ)/(scale N)^2)) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| ≤
      min (2*(N:ℝ)/q+1) (C*(N:ℝ)/scale N)) ∧
    (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ ≤ C*(q:ℝ)*(N:ℝ)/scale N) ∧
    (∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → ∀ (q : ℕ) [NeZero q] (a : ZMod q),
      |GRH.centeredMoebiusBilinear q a N| ≤ ε*(N:ℝ)) := by sorry
