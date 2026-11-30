-- Prove2me | Theorems.hex_59.hex_02.Thm_MaoLowDegree_Counterexample_tl_test_program
-- name    : MaoLowDegree.Counterexample.tl_test_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:04.286135+00:00
-- url     : https://prove2.me/theorems/5902b1b6-6ee8-41a1-a2e2-85946cdf2360
-- title:
--   The block tensor rank test runs in quadratic time on the bit RAM
-- statement:
--   Fix an integer $B\ge1$. There is one deterministic bit program $A$, with no coins and no advice, such that:
--
--   1. $A$ satisfies `QuadraticTest`: positive word factor, halting within $Cn^2$ steps on every graph input for all large $n$, and halting with a one-bit output on every input;
--   2. for all sufficiently large $n$ and every graph $Y$ on $n$ vertices, the output of $A$ on the encoding of $Y$ is exactly the one bit `tlTest B Y`, i.e. $A$ outputs "planted" iff the block tensor lifts of the anchor columns of $Y$ are linearly dependent over $\mathbb F_2$.
--
--   This is the analogue of the running-time analysis of Algorithm 1 (Section 3.4): the lifted matrix has at most $n$ rows and $2^{\lfloor\log_2 n/5\rfloor}$ columns, so Gaussian elimination costs $o(n^2)$ bit operations.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, §3.1 Algorithm 1 p.12 and the running-time paragraph in the proof of Theorem 1.2, p.14

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_test_program (B : ℕ) (hB : 1 ≤ B) :
    ∃ A : BitProgram, QuadraticTest A ∧
      ∀ᶠ n : ℕ in atTop, ∀ Y : Graph n, ∀ out : List Bool,
        outputMass A n (graphInput Y) [] out = if out = [tlTest B Y] then 1 else 0 := by sorry

end MaoLowDegree.Counterexample
