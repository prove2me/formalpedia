-- Prove2me | Theorems.hex_8b.hex_97.Thm_GRH_centered_bilinear_log_moments_have_cubic_factorial_growth
-- name    : GRH.centered_bilinear_log_moments_have_cubic_factorial_growth
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T09:20:36.253523+00:00
-- url     : https://prove2.me/theorems/8b972514-c501-41b1-ba0a-fca586e8adc8
-- title:
--   Cubic-factorial growth for every logarithmic moment of the centered bilinear sum
-- statement:
--   There is r>0 such that for each q a single constant C(q) satisfies 0≤M_k(q,a)≤C(q)(3k)!/r^k for every residue a and every order k. The series with terms M_k t^k/(3k)! converges whenever 0<t<r. Here M_k is the supremum over N of |B(q,a,N)| times log(N+1)^k/(N+1).
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 . Each individual supremum is finite by https://prove2.me/submissions/82877cff-4a5c-49c0-a73d-73af2b5193d0 .

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments GRH.ExponentialMoebius

theorem GRH.centered_bilinear_log_moments_have_cubic_factorial_growth : ∃ r : ℝ, 0<r ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℝ, 0≤C ∧
    ∀ a : ZMod q, (∀ k : ℕ, 0≤ moment q a k ∧ moment q a k ≤ C*((3*k).factorial:ℝ)/r^k) ∧
      ∀ t : ℝ, 0<t → t<r → Summable (fun k : ℕ => moment q a k*t^k/((3*k).factorial:ℝ)) := by sorry
