-- Prove2me | Theorems.hex_b0.hex_89.Thm_GRH_centered_moebius_vinogradov_korobov_saving_below_three_fifths
-- name    : GRH.centered_moebius_vinogradov_korobov_saving_below_three_fifths
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T12:23:41.971496+00:00
-- url     : https://prove2.me/theorems/b089c577-ee7d-5a08-a592-6136ca8db7b7
-- title:
--   Fixed-modulus centered Möbius cancellation at every logarithmic exponent below three fifths
-- statement:
--   At every fixed nonzero modulus and every exponent alpha strictly between one half and three fifths there are constants shared by all residues and characters. Twisted Möbius prefixes and the centered bilinear progression sum are bounded by K(N+1) exp(-c(1+log(N+1))^alpha). The kth logarithmic moment is at most K ceil(k/alpha)!/(c^2)^k. The corresponding factorial-normalized series converges for 0<t<c^2.
-- source:
--   Masullo Riemann hypothesis specialization. Work on the assigned centered Möbius progression bilinear power bound, https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . The previous fixed-modulus square-root logarithmic bound and the two-point-correlation strip theorem, https://prove2.me/theorems/b1f7be70-92b4-4f91-bf08-3ba61f2dc057 and https://prove2.me/theorems/8f37469d-ccc5-4943-bca9-12b33e841456 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.NumberTheory.LSeries.DirichletContinuation

theorem GRH.centered_moebius_vinogradov_korobov_saving_below_three_fifths (q : ℕ) [NeZero q] (α : ℝ) (ha : 1/2 < α) (hb : α < 3/5) :
    ∃ c : ℝ, 0<c ∧ ∃ K : ℝ, 0≤K ∧
      (∀ (χ : DirichletCharacter ℂ q) (N : ℕ),
        Real.exp (c*(1+Real.log ((N:ℝ)+1))^α) *
          ‖∑ n ∈ Finset.Icc 1 N, χ n*(ArithmeticFunction.moebius n:ℂ)‖ ≤ K*((N:ℝ)+1)) ∧
      (∀ (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| *
        Real.exp (c*(1+Real.log ((N:ℝ)+1))^α) ≤ K*((N:ℝ)+1)) ∧
      ∀ a : ZMod q, (∀ k : ℕ, 0≤GRH.LogMoments.moment q a k ∧
        GRH.LogMoments.moment q a k ≤ K*((⌈(k:ℝ)/α⌉₊).factorial:ℝ)/(c^2)^k) ∧
        ∀ t : ℝ, 0<t → t<c^2 → Summable (fun k : ℕ =>
          GRH.LogMoments.moment q a k*t^k/((⌈(k:ℝ)/α⌉₊).factorial:ℝ)) := by sorry
