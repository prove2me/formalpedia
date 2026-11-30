-- Prove2me | Theorems.hex_93.hex_80.Thm_GRH_reduced_moebius_harmonic_square_correction_variation
-- name    : GRH.reduced_moebius_harmonic_square_correction_variation
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T14:27:37.200314+00:00
-- url     : https://prove2.me/theorems/9380fff2-03a1-4123-a140-67ab29295f14
-- title:
--   Variation of the squared reduced Möbius harmonic correction
-- statement:
--   Write Hq(u) for the reduced Möbius harmonic sum through u and A(u)=u Hq(u). For every nonzero modulus and integers s≤t, the change in A has absolute value at most 2(t−s). The change in its square has absolute value at most 2(t²−s²).
-- source:
--   Masullo Riemann hypothesis specialization. The assigned centered Möbius estimate is https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . The sharp harmonic estimate is https://prove2.me/theorems/ade37461-c107-420f-8794-acb22367614a .

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear

theorem GRH.reduced_moebius_harmonic_square_correction_variation (q : ℕ) [NeZero q] (s t : ℕ) (hst : s ≤ t) :
    |(t:ℝ)*GRH.reducedMoebiusHarmonic q t - (s:ℝ)*GRH.reducedMoebiusHarmonic q s| ≤
      2*((t:ℝ)-s) ∧
    |((t:ℝ)*GRH.reducedMoebiusHarmonic q t)^2 -
      ((s:ℝ)*GRH.reducedMoebiusHarmonic q s)^2| ≤ 2*((t:ℝ)^2-(s:ℝ)^2) := by sorry
