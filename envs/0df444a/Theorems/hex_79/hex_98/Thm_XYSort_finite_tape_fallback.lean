-- Prove2me | Theorems.hex_79.hex_98.Thm_XYSort_finite_tape_fallback
-- name    : XYSort.finite_tape_fallback
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:02:35.477225+00:00
-- url     : https://prove2.me/theorems/799852d9-888b-5884-b987-74b2fa37e9f1
-- title:
--   From a finite count of slow tapes to the Las Vegas bound for sorting $X+Y$
-- statement:
--   Let $P$ be a fixed program with room for the output, and let $c,d,e$ be nonnegative integers. Define the budget and two deadlines by
--
--   $$g(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor),\quad a=cg(n),\quad b=dn^2(1+\lfloor\log_2 n\rfloor)+1,$$
--
--   using the natural-number convention $\log_2 0=0$. Assume that on every input and every word tape the machine has halted by $b$ and its output at $b$ is a sorted enumeration of the cells. For each input with $n\ge N\ge2$, assume all tapes outside a set of at most an $e/n^5$ fraction of the length-$a$ word prefixes halt by $a$.
--
--   Then $P$ has Las Vegas correctness on all inputs. For some positive integer $C$, uniformly for $n\ge N$ and real inputs $X,Y$, its running time $T$ satisfies
--
--   $$\mathbb E[T]\le Cg(n),\qquad n^5\Pr[T>Cg(n)]\le C.$$
--
--   This reduces the final probability and expectation calculation to counting finite strings of random words for a given correct implementation.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 18, Section 6.5, last two paragraphs. This is the conditional running-time implication for the mission’s recursive probability model. It does not assert the existence of the program.

import Definitions.hex_97.hex_87.Def_XYRuntime
import Mathlib.Data.Fintype.Pi
open XYSort

theorem XYSort.finite_tape_fallback (P : Program) (c d e N : ℕ) (hN : 2 ≤ N)
    (impl : ∀ (n : ℕ) (X Y : Fin n → ℝ),
      let a := c * budget n
      let b := d * (n^2 * (Nat.log 2 n + 1)) + 1
      2*n^2 ≤ radix P n ∧
      (∀ tape, halted P (run P X Y tape b) = true ∧ sortedOutput X Y (run P X Y tape b)) ∧
      (N ≤ n → ∃ B : Finset (Fin a → Fin (radix P n)),
        (B.card:ℝ) / (radix P n:ℝ)^a * (n:ℝ)^5 ≤ (e:ℝ) ∧
        ∀ tape : ℕ → Fin (radix P n), (fun i : Fin a => tape i.val) ∉ B →
          halted P (run P X Y tape a) = true)) :
    lasVegas P ∧ ∃ C : ℕ, 0 < C ∧ ∀ n ≥ N, ∀ X Y : Fin n → ℝ,
      meanAtMost P X Y (C * budget n) ∧
      tailProb P X Y (C * budget n) * (n:ℝ)^5 ≤ (C:ℝ) := by sorry
