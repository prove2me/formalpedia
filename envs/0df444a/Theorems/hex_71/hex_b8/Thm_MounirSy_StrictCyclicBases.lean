-- Prove2me | Theorems.hex_71.hex_b8.Thm_MounirSy_StrictCyclicBases
-- name    : MounirSy.StrictCyclicBases
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-18T01:09:24.576491+00:00
-- url     : https://prove2.me/theorems/71b864e6-6873-58da-92bc-8acc87fa7ad2
-- title:
--   Asymptotically optimal restricted additive bases for every large cyclic group
-- statement:
--   For every $\varepsilon>0$ and **every sufficiently large integer** $N$, there exists $A\subseteq\mathbb Z/N\mathbb Z$ such that every residue equals $x+y$ for two **distinct** elements $x,y\in A$ and
--   $$
--   \left|\frac{|A|}{\sqrt N}-\sqrt 2\right|<\varepsilon.
--   $$
--   Counting unordered pairs shows that the constant is sharp. The order may be prescribed, including a prime. This strengthens the variant after Problem 33 of Ben Green's *100 Open Problems*.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.3.0/results/013-strict-bases/Directions.lean#L4062-L4074

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter

theorem MounirSy.StrictCyclicBases :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ A : Finset (ZMod N),
        (∀ z : ZMod N, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = z) ∧
        |(A.card : ℝ) / Real.sqrt N - Real.sqrt 2| < ε := by sorry
