-- Prove2me | Theorems.hex_c1.hex_a8.Thm_FourBlockIP350_NF_solve_correct
-- name    : FourBlockIP350.NF.solve_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:06:43.950133+00:00
-- url     : https://prove2.me/theorems/c1a82fcd-27c8-529d-a9da-1fb627419b84
-- title:
--   Correctness of the two-phase generalized $n$-fold solver
-- statement:
--   Let `bs` be a best-step oracle meeting `BSSpec`. Let $Q$ be a bounded generalized $n$-fold program with $k\times k$ blocks, $k,n>0$, and finite box bounds. Assume the padding has length at least $\mathrm{dpNeed}(3k,\Delta'+1,G(3k,\Delta'+1))$, where $\Delta'$ is the largest absolute block entry.
--
--   The solver first checks the box. In phase 1 it optimizes an auxiliary slack program with $n+1$ bricks of block size $3k$; its optimum is $0$ iff $Q$ is feasible. In phase 2 it augments from the projected feasible point. The encoded output is the encoding of a correct answer: an optimal solution with its value, or a report of infeasibility. It is never 'unbounded', since all bounds are finite.
--
--   Together with the polynomial running time this gives Theorem 2.8.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation for generalized n-fold IPs: Eisenbrand–Hunkenschröder–Klein, arXiv:1802.06289, Section 3

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec

namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
theorem solve_correct (bs : BS) (hbs : BSSpec bs) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (Q : BoundedNFold k n) (pad : List Unit)
    (hpad : dpNeed (3 * k) (maxEntry Q.blocks + 1) (graverBound (3 * k) (maxEntry Q.blocks + 1))
      ≤ pad.length) :
    ∃ a : Answer (LocalCol k n), CorrectAnswer Q.program a ∧ a ≠ Answer.unbounded ∧
      encAnsL (solveL bs (instData Q) pad) = encAnswer (localOrder k n) a := by sorry

end FourBlockIP350.NF
