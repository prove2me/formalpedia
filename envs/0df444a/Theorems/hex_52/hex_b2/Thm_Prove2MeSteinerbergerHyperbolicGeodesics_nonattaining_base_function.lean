-- Prove2me | Theorems.hex_52.hex_b2.Thm_Prove2MeSteinerbergerHyperbolicGeodesics_nonattaining_base_function
-- name    : Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:58:40.073543+00:00
-- url     : https://prove2.me/theorems/52b27261-7e69-5a6b-bee0-aaf0b6d1c4c3
-- title:
--   Positive unattained supremum, approximated by simple closed geodesics
-- statement:
--   On a compact quotient of the upper half-plane by a free properly discontinuous orientation-preserving hyperbolic action, there is a smooth invariant real function of zero area integral and M>0. Every closed geodesic has absolute average strictly below M. Simple closed geodesics have averages above M−ε for every ε>0. For each fixed length bound, all corresponding absolute averages lie a uniform positive distance below M. [Original source](https://doi.org/10.1017/S0004972718001636) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/HYPERBOLIC.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/REVIEW.md)
-- source:
--   Steinerberger, Question 1.3, closed orientable hyperbolic surfaces, https://doi.org/10.1017/S0004972718001636

import Definitions.hex_1b.hex_bd.Def_Prove2MeSteinerbergerHyperbolicGeodesics

open Prove2MeSteinerbergerHyperbolicGeodesics

open scoped BigOperators

theorem Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function {Γ : Type*} [Group Γ] [MulAction Γ Half]
    (D : Set Plane) (hΓ : CompactHyperbolicAction Γ) (hD : FundamentalRegion Γ D) :
    ∃ f : Plane → ℝ, SmoothMeanZero Γ D f ∧ ∃ M : ℝ, 0 < M ∧
      (∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean f c T| < M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Half, ∃ T : ℝ,
        SimpleClosed Γ c T ∧ M-ε < mean f c T) ∧
      ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ → Half, ∀ T : ℝ,
        Closed Γ c T → T ≤ L → |mean f c T| ≤ M-η := by sorry
