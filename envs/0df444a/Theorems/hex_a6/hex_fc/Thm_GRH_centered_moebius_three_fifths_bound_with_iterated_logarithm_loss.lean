-- Prove2me | Theorems.hex_a6.hex_fc.Thm_GRH_centered_moebius_three_fifths_bound_with_iterated_logarithm_loss
-- name    : GRH.centered_moebius_three_fifths_bound_with_iterated_logarithm_loss
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T13:16:53.556006+00:00
-- url     : https://prove2.me/theorems/a6fc8b50-08ae-4211-8e3b-3d40a4e03769
-- title:
--   An endpoint three-fifths bound for centered Möbius progressions and all character twists
-- statement:
--   For each nonzero modulus q, one pair of constants c,K gives a saving exp(-c(L/(1+log L))^(3/5)) for every Dirichlet-character Möbius prefix, every residue-class Möbius prefix, the centered bilinear sum, and the principal reduced harmonic sum. Here L=1+log(N+1), with the factor K(N+1) on prefix sums and K on the harmonic sum.
-- source:
--   Masullo Riemann hypothesis specialization, assigned centered Möbius progression bilinear estimate. https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 Sharpens the positive-slack estimate at all exponents below three fifths. https://prove2.me/submissions/2249abb5-2ecb-402c-ad68-ba1a01099615

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.NumberTheory.LSeries.DirichletContinuation

theorem GRH.centered_moebius_three_fifths_bound_with_iterated_logarithm_loss (q : ℕ) [NeZero q] :
    ∃ c : ℝ, 0<c ∧ ∃ K : ℝ, 0≤K ∧
      (∀ (χ : DirichletCharacter ℂ q) (N : ℕ),
        Real.exp (c*((1+Real.log ((N:ℝ)+1))/(1+Real.log (1+Real.log ((N:ℝ)+1))))^(3/5:ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 N, χ n*(ArithmeticFunction.moebius n:ℂ)‖ ≤ K*((N:ℝ)+1)) ∧
      (∀ (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| *
        Real.exp (c*((1+Real.log ((N:ℝ)+1))/(1+Real.log (1+Real.log ((N:ℝ)+1))))^(3/5:ℝ)) ≤ K*((N:ℝ)+1)) ∧
      (∀ (a : ZMod q) (N : ℕ), |GRH.LogarithmicMoebius.residue a N| *
        Real.exp (c*((1+Real.log ((N:ℝ)+1))/(1+Real.log (1+Real.log ((N:ℝ)+1))))^(3/5:ℝ)) ≤ K*((N:ℝ)+1)) ∧
      ∀ N : ℕ, |GRH.reducedMoebiusHarmonic q N| *
        Real.exp (c*((1+Real.log ((N:ℝ)+1))/(1+Real.log (1+Real.log ((N:ℝ)+1))))^(3/5:ℝ)) ≤ K := by sorry
