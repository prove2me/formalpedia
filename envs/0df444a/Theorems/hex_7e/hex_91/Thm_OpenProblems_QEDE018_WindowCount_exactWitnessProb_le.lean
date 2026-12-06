-- Prove2me | Theorems.hex_7e.hex_91.Thm_OpenProblems_QEDE018_WindowCount_exactWitnessProb_le
-- name    : OpenProblems.QEDE018.WindowCount.exactWitnessProb_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:23.797484+00:00
-- url     : https://prove2.me/theorems/7e91a553-bffe-4e2d-9c3f-660cee937f7d
-- title:
--   First-moment bound for periodic witnesses of a given size
-- statement:
--   In the setting of QED-E018, for $a\ge1$ let $w(a)$ be the number of ordered pairs of commuting permutations of $[a]$ generating a transitive action (`transitivePairCount`). For $c\ge1$ and $a\ge1$, the probability that $n$ uniformly random tiles over $[c]$ have an injective periodic witness of size exactly $a$ is at most
--   $$\binom na\,\frac{w(a)}{c^{2a}}.$$
--
--   Each support carries $w(a)$ witness structures, each holding with probability $c^{-2a}$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem exactWitnessProb_le (c n a : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) :
    tupleProb c n (fun T => hasSize T a) ≤
      (n.choose a : ℝ) * (transitivePairCount a : ℝ) / (c : ℝ) ^ (2 * a) := by sorry
end OpenProblems.QEDE018.WindowCount
