-- Prove2me | Theorems.hex_80.hex_ac.Thm_OAI_Computability_MultitapeWeakETH_main_of_weakETH
-- name    : OAI.Computability.MultitapeWeakETH.main_of_weakETH
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T21:58:47.403392+00:00
-- url     : https://prove2.me/theorems/80acb4f0-b261-5673-98c2-17f234e4f1fa
-- title:
--   Theorem 1.2 — under Weak ETH, $\Omega(n\sqrt{\log n})$ steps for the low product bits, for choice machines
-- statement:
--   Theorem 1.2 (p. 1): “Assume variable-count Weak ETH. For every deterministic multitape machine that multiplies exactly there are constants $c > 0$ and $n_0$ such that, for each $n \ge n_0$, some pair of $n$-bit operands requires at least $c\,n\sqrt{\log n}$ steps.”
--
--   **Statement** (`WeakETH` implies `MainStatement`). Assume `WeakETH`. Let $M$ be any `Machine`: finitely many tapes, symbols and states, a finite nonempty set of choices with one transition rule each, accepting states, an output interval on one tape whose offset may depend on $n$, and optionally an input layout, that is, for each $n$ an arbitrary starting configuration, independent of the operands, with the two $n$-bit operands written on two non-overlapping intervals. The low product of $x, y$ is their product modulo $2^n$. Then:
--
--   1. there are $c>0$ and $n_0$ such that for all $n \ge n_0$ and all $T$: if some probability distribution on choice sequences of length $T+1$ gives average success at least $2^{-n/100}$, then $c\,n\sqrt{\log_2 n} \le T$. Success on a choice sequence is the fraction of operand pairs on which the machine, within $T$ steps, halts in an accepting state with an output differing from the low product in at most $n/100$ positions.
--   2. if $M$ is sound (every output produced in time is exactly the low product), there are $c>0$ and $n_0$ such that for all $n \ge n_0$ and all $T$: if on at least a $2^{-n/100}$ fraction of operand pairs some choice sequence of length $T+1$ produces an output in time, then $c\,n\sqrt{\log_2 n} \le T$.
--
--   *Formalization note.* Theorem 1.2 speaks of deterministic machines that multiply exactly and of the full product. The Lean statement concerns machines with a set of choices (a deterministic machine is the case of one choice), only the low $n$ product bits, up to $n/100$ wrong bits, and the success threshold $2^{-n/100}$; it does not state the case of exact deterministic multipliers separately. The distribution on choice sequences may depend on $n$ and $T$ and is arbitrary, so it may be concentrated on one sequence. The starting configuration of a layout and the output offset are arbitrary functions of $n$, with no computability condition; the constants may depend on $M$, including these. The paper allows initial data of this kind in its transposition theorem (Theorem 8.4, p. 38). `WeakETH` is the hypothesis for deterministic multitape machines on 3-CNF formulas, as in the definitions.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf, p. 1, Theorem 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean (result families 379 and 109), Apache License 2.0

import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH

namespace OAI.Computability.MultitapeWeakETH

theorem main_of_weakETH (weak : WeakETH) : MainStatement := by
  sorry

end OAI.Computability.MultitapeWeakETH
