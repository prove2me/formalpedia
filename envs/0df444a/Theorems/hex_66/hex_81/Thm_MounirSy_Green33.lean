-- Prove2me | Theorems.hex_66.hex_81.Thm_MounirSy_Green33
-- name    : MounirSy.Green33
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T20:43:00.064485+00:00
-- url     : https://prove2.me/theorems/6681914c-bb2e-52ce-bc70-b5a2565b9887
-- title:
--   Ben Green’s Problem 33 — asymptotically optimal additive bases in cyclic groups
-- statement:
--   For every $\varepsilon>0$ there are arbitrarily large positive integers $q$ admitting a set $A\subseteq\mathbb Z/q\mathbb Z$ such that
--   $$
--    A+A=\mathbb Z/q\mathbb Z,\qquad \left|\frac{|A|}{\sqrt q}-\sqrt{2}\right|<\varepsilon .
--   $$
--   This is Ben Green's Problem 33 in *100 Open Problems*, p. 18. Repetition of summands is allowed. The additional question about prime orders is separate.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.2.0/results/012-green-33/Green33.lean#L2409-L2432

import Mathlib

open Finset Filter
open scoped Pointwise Topology

theorem MounirSy.Green33 :
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ q : ℕ+ in atTop,
        ∃ A : Finset (ZMod q),
          A + A = Finset.univ ∧
          |((A.card : ℝ) / Real.sqrt q - Real.sqrt 2)| < ε := by sorry
