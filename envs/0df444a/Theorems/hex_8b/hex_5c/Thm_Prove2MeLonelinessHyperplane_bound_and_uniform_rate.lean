-- Prove2me | Theorems.hex_8b.hex_5c.Thm_Prove2MeLonelinessHyperplane_bound_and_uniform_rate
-- name    : Prove2MeLonelinessHyperplane.bound_and_uniform_rate
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:50:13.961288+00:00
-- url     : https://prove2.me/theorems/8b5cc9c9-6942-5063-8d8f-4e7ef2a53878
-- title:
--   Deterministic bound and uniform concentration over all shifts
-- statement:
--   For every primitive nonzero integer normal in at least two coordinates whose hyperplane contains a positive distinct real vector, every sampled speed and real shift obeys the stated upper bound. For each ε>0 there is a constant C and a threshold such that the sample is nonempty and the fraction with supremum deficit at least ε is at most C/N beyond that threshold. [Original source](https://arxiv.org/html/2609.06259v2#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/loneliness-on-a-hyperplane/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/loneliness-on-a-hyperplane/LEAN.md)
-- source:
--   Matthias Beck and Samuel Everett, section 4, maximum loneliness subject to a fixed relation, https://arxiv.org/html/2609.06259v2#S4

import Definitions.hex_78.hex_a2.Def_Prove2MeLonelinessHyperplane

open Prove2MeLonelinessHyperplane

open scoped BigOperators

theorem Prove2MeLonelinessHyperplane.bound_and_uniform_rate (k : ℕ) (_hk : 2 ≤ k) (m : Fin k → ℤ) (_hm : PrimitiveNormal m)
    (_hadm : Admissible m) :
    (∀ N : ℕ, ∀ v ∈ box m N, ∀ s : Fin k → ℝ, shifted v s ≤ upper m s) ∧
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (box m N).Nonempty ∧ failureFraction m N ε ≤ C/(N : ℝ) := by sorry
