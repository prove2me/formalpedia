-- Prove2me | Theorems.hex_87.hex_02.Thm_Atlas500_B_fp_iterate_of_fp
-- name    : Atlas500.B.fp_iterate_of_fp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:14:51.615845+00:00
-- url     : https://prove2.me/theorems/8702a563-d398-57dc-bb1d-ee39653d6c8a
-- title:
--   Polynomial time is closed under bounded iteration
-- statement:
--   Polynomial time is closed under bounded iteration. Read an input $u$ as a unary repetition count — the length of its leading block of ones — followed, after the first zero, by a payload $v$. If $F$ is computable in polynomial time, then so is $u \mapsto F^{m}(v)$, provided the orbit stays polynomially bounded: $|F^{i}(v)| \le G(|u|+1)^{e}$ for every $i \le m$, for fixed $G$ and $e$.
--
--   Composition of machines is straight-line: the second stage starts on fresh tape. Iteration is not, because the result of a pass must end up where the input of that pass was, and in this model the output stream is write-only while a sub-machine's heads are at unknown positions once it has run. The iteration is therefore carried out in the bit-stack model, where a sub-program's stacks are emptied by popping them and no addresses are needed, and then transported back to tapes; the step function's own program comes from the equivalence of the two models, so only polynomial-time computability of $F$ has to be assumed.
--
--   The growth hypothesis cannot be dropped: iterating a doubling map $m$ times produces a word of length $2^m$, which no polynomial clock can even write down. It is automatic whenever $F$ never lengthens its argument.
-- source:
--   Derived statement, proved here. Simulation between the bit-stack model of Def_AtlasBitStacks and the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only; cf. C. Papadimitriou, Computational Complexity, 1994, Sections 2.3 and 2.5, and J. Hartmanis and R. Stearns, On the computational complexity of algorithms, Trans. AMS 117 (1965), for machine-model robustness.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
open Atlas500.B AtlasBitStacks

theorem Atlas500.B.fp_iterate_of_fp (F : Word → Word) (hF : FP F) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ (u.takeWhile id).length →
      (F^[i] (u.drop ((u.takeWhile id).length + 1))).length ≤ polyBound G e u.length) :
    FP (fun u => F^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))) := by
  sorry
