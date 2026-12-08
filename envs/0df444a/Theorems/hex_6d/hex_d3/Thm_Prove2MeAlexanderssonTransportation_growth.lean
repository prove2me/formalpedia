-- Prove2me | Theorems.hex_6d.hex_d3.Thm_Prove2MeAlexanderssonTransportation_growth
-- name    : Prove2MeAlexanderssonTransportation.growth
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:53.537367+00:00
-- url     : https://prove2.me/theorems/6dd3044b-798f-58d4-a0b5-ad2e09f437ea
-- title:
--   A square-root-logarithmic lower bound on nonreal roots
-- statement:
--   For some c>0 and all sufficiently large integers m, the number of nonreal roots in the Ehrhart numerator counted with multiplicity is at least c times √(m log m). [Original source](https://github.com/PerAlexandersson/RealRooted/issues/2627) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/sources.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/FORMALIZATION.md)
-- source:
--   Per Alexandersson, transportation polytopes with an entry above one in both margin vectors, https://github.com/PerAlexandersson/RealRooted/issues/2627

import Definitions.hex_5c.hex_0f.Def_Prove2MeAlexanderssonTransportation

open Prove2MeAlexanderssonTransportation

open scoped BigOperators

theorem Prove2MeAlexanderssonTransportation.growth :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      c*Real.sqrt ((m : ℝ)*Real.log m) ≤ (nonrealMultiplicity (hStar m) : ℝ) := by sorry
