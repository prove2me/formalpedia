-- Prove2me | Theorems.hex_50.hex_85.Thm_BackreferenceMatching_theorem_9
-- name    : BackreferenceMatching.theorem_9
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:16:12.023631+00:00
-- url     : https://prove2.me/theorems/50851753-4a63-5dbe-a24b-99fbbcce933a
-- title:
--   Theorem 9. Two time bounds for consecutive copies of one substring
-- statement:
--   For $\alpha\ge2$, decide whether $w=u\,v^\alpha z$ where $u,v,z$ match $X,Y,Z$, respectively. Let $s=|X|+|Y|+|Z|$ and $n=|w|$. One algorithm takes $(2^{O(s^2)}+\alpha\,2^{O(s)})n\log n$ time. A second takes $\operatorname{poly}(s+\alpha)n\log^2 n$ time. Both match $\alpha$ identical copies of $v$.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 9 (§6 and Appendix C). https://arxiv.org/html/2605.07289v1#Thmtheorem9

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem theorem_9 (q : ℕ) :
    ∃ (p₁ p₂ : Program) (a c : ℕ), 0 < c ∧
      ∀ (x y z : Reg q) (α : ℕ), 2 ≤ α → ∀ w : Word q,
        let s := regSize x + regSize y + regSize z
        let input := repetitionInput x y z α w
        let goal := RepeatedBlock x y z α w
        DecidesWithin p₁ a q input goal
          ((2 ^ (c * s^2) + α * 2 ^ (c * s)) * (w.length + 1) * logFactor w.length) ∧
        DecidesWithin p₂ a q input goal
          ((s + α + 1)^c * (w.length + 1) * (logFactor w.length)^2) := by
  sorry

end BackreferenceMatching
