-- Prove2me | Theorems.hex_a6.hex_d7.Thm_Prove2MeSteinerbergerFlatTorusLength_unstable_length
-- name    : Prove2MeSteinerbergerFlatTorusLength.unstable_length
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:56:27.006671+00:00
-- url     : https://prove2.me/theorems/a6d7e220-0fa9-5039-bf48-1295b81e1086
-- title:
--   Explicit higher-dimensional analytic family with exact growing optimal length
-- statement:
--   For every m≥1 and N≥1 in dimension m+2, the written finite cosine sum has maximum absolute average m+exp(−N²). The shortest primitive direction achieving it has length exactly √(1+N²). [Original source](https://doi.org/10.1017/S0004972718001636) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/LENGTH.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/REVIEW.md)
-- source:
--   Stefan Steinerberger, Question 1.3, positive higher-dimensional torus result and length obstruction, https://doi.org/10.1017/S0004972718001636

import Definitions.hex_21.hex_cb.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.unstable_length (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by sorry
