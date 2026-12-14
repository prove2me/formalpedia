-- Prove2me | Theorems.hex_7e.hex_4e.Thm_Prove2MeAlmironMoyanoWilfThreshold_uniform_at_generator_count
-- name    : Prove2MeAlmironMoyanoWilfThreshold.uniform_at_generator_count
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:29:43.958486+00:00
-- url     : https://prove2.me/theorems/7e4e0461-a4e9-5833-a1d5-043045715404
-- title:
--   The threshold stays sharp across semigroups at each fixed generator count
-- statement:
--   For m≥2 and 1≤r≤m, the smallest positive threshold sufficient for every normalized module with exactly r minimal generators over any numerical semigroup of multiplicity m equals m. [Original source](https://arxiv.org/html/2012.01358v3#S4.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/MODULE-THRESHOLDS.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/LEAN.md)
-- source:
--   Almirón–Moyano-Fernández, Question 4.13, https://arxiv.org/html/2012.01358v3#S4.SS2

import Definitions.hex_84.hex_70.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfThreshold.uniform_at_generator_count (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    IsLeast {k | 0 < k ∧ ∀ S D : Set ℕ, Semigroup S → multiplicity S=m →
      ModuleFor S D → generators S D=r → 0 ≤ wilfValue D k} m := by sorry
