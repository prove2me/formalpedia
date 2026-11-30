-- Prove2me | Theorems.hex_a3.hex_56.Thm_GRH_centered_moebius_moments_at_factorial_order_five_thirds_with_logarithmic_weight
-- name    : GRH.centered_moebius_moments_at_factorial_order_five_thirds_with_logarithmic_weight
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T13:16:33.252797+00:00
-- url     : https://prove2.me/theorems/a356d8f1-fe79-4c0e-bc2d-f051ca82ff72
-- title:
--   Centered Möbius logarithmic moments at factorial order five thirds with an explicit logarithmic weight
-- statement:
--   At each fixed nonzero modulus, the kth centered logarithmic moment is bounded uniformly over all residues by K ceil(5k/3)! (A(1+log(k+1)))^k. After division by that factorial and the kth power of 1+log(k+1), its power series converges throughout 0<t<1/A.
-- source:
--   Masullo Riemann hypothesis specialization, assigned centered Möbius progression bilinear estimate. https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 The earlier positive-slack factorial estimate and the assigned power-bound moment criterion. https://prove2.me/submissions/2249abb5-2ecb-402c-ad68-ba1a01099615 https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

theorem GRH.centered_moebius_moments_at_factorial_order_five_thirds_with_logarithmic_weight (q : ℕ) [NeZero q] :
    ∃ A : ℝ, 0<A ∧ ∃ K : ℝ, 0≤K ∧
      (∀ (a : ZMod q) (k : ℕ), 0 ≤ GRH.LogMoments.moment q a k ∧
        GRH.LogMoments.moment q a k ≤
          K*((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k) ∧
      ∀ (a : ZMod q) (t : ℝ), 0<t → t<1/A → Summable (fun k : ℕ =>
        GRH.LogMoments.moment q a k*t^k /
          (((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(1+Real.log ((k:ℝ)+1))^k)) := by sorry
