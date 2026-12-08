-- Prove2me | Theorems.hex_5a.hex_4f.Thm_AHU_Models_theorem_1_1
-- name    : AHU.Models.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:17.044969+00:00
-- url     : https://prove2.me/theorems/5a4fac4b-7c40-5d9b-9e9a-ff9629852d52
-- title:
--   Theorem 1.1 — every RAM program has an equivalent RASP program whose time complexity is within a constant factor, under uniform and under logarithmic cost
-- statement:
--   Let the cost criterion be uniform or logarithmic, and fix any measure of input size. For every RAM program $P$ there are a constant $k$ and a RASP program $P'$ such that $P'$ is equivalent to $P$ (on every input tape, $P'$ halts exactly when $P$ does, with the same output tape) and, for every $n$, the time complexity of $P'$ at $n$ is at most $k\,T(n)$, where $T(n)$ is the time complexity of $P$.
--
--   Differences from the source:
--   - encoding: 'if costs of instructions are either uniform or logarithmic' → cc : CostCriterion, an inductive type with exactly the constructors uniform and logarithmic, universally quantified; reason: Lean convention; the same two cases
--   - reading: inputs of size n, the size measure being left unspecified (p. 12; p. 17: 'this measure is independent of the way in which the size of the input is determined') → an arbitrary input-size measure size : List ℤ → ℕ, universally quantified; reason: the book fixes no size measure; the statement is made for every one
--   - generalization: 'every RAM/RASP program of time complexity T(n)' (a program whose time complexity is defined) → every program; where it does not halt on some input of size n, T(n) = ⊤ and the time bound at n holds trivially, but equivalence is still required on every input; reason: for a program whose time complexity is defined for every n this is the book's statement verbatim
--   - encoding: 'an equivalent program' (same mapping from input tapes to output tapes, a partial mapping, p. 7) → ∀ x y, Outputs P' x y ↔ Outputs P x y, where Outputs P x y says that P halts on input tape x with exactly y printed on its output tape; reason: Lean convention; the same partial input-output mapping, with divergence on the same inputs
--   - encoding: time complexity T(n) = maximum over inputs of size n of the sum of instruction costs, undefined where the program does not halt (p. 12) → timeComplexity cc P size n = ⨆ over inputs x with size x = n of the run cost, in ℕ∞, with ⊤ for a non-halting run, and the bound read in ℕ∞ (k · T(n)); reason: Lean convention; on every n where the book's T(n) is defined the value is the same
--   - reading: RASP instructions encoded by integers, Fig. 1.12 giving 'one possible encoding' (p. 15); invalid operation codes halt (p. 18) → the operation codes of Fig. 1.12 (1 LOAD i, …, 18 HALT); any other code, a negative register address or a negative jump target halts the machine; reason: Fig. 1.12 is the encoding the book's proofs use (Fig. 1.13); a different fixed encoding changes the theorems only by a constant
--   - reading: RASP logarithmic cost: 'we must charge not only for evaluating an operand, but also for accessing the instruction itself', l(LC), given by example for ADD =i and ADD i (p. 16) → the instruction in registers j, j+1 costs l(j) plus the Fig. 1.11 cost of the corresponding RAM instruction (an invalid one as HALT); reading register j+1 is not charged (footnote, p. 16); reason: the book's two examples are exactly this rule; it fixes the cost of the other instructions in the same way
--   - reading: RAM conventions the book leaves open or states informally: undefined instructions (STORE =i, READ =i) 'may be considered equivalent to HALT', indirect addressing through j ≤ 0 (p. 7; the glyph is read as ≤ with the proof on p. 32, where a pointer register holding 0 halts) and division by zero halt (p. 7); nothing is said about reading past the last input square, a location counter outside the program, or the cost of the instruction at which the machine halts → each of these halts the machine; every executed instruction, the halting one included, is charged its Fig. 1.11 cost where that cost is defined and 1 (the cost of HALT) otherwise; labels are instruction indices; reason: the book's own rule 'undefined = HALT' extended to the remaining undefined situations; it changes costs by at most one unit per run and no input-output behaviour of a program that never meets them
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 1.1, p. 16

import Mathlib
import Definitions.hex_29.hex_5c.Def_AHU_Models_RAM
import Definitions.hex_8e.hex_5e.Def_AHU_Models_RASP

namespace AHU.Models

/-- **Theorem 1.1** (Aho, Hopcroft & Ullman 1974, p. 16): if costs of instructions are either
uniform or logarithmic, for every RAM program of time complexity `T(n)` there is a constant `k`
such that there is an equivalent RASP program of time complexity `k T(n)`.

`T = RAM.timeComplexity cc P size` is the worst-case time of `P` over inputs of size `n` (p. 12),
for an arbitrary input-size measure `size` (the book fixes none, p. 17), with value `⊤` where `P`
does not halt on some input of size `n`. "Equivalent" means the same partial mapping from input
tapes to output tapes (p. 7). -/
theorem theorem_1_1 (cc : CostCriterion) (size : List ℤ → ℕ) (P : RAM.Program) :
    ∃ (k : ℕ) (P' : RASP.Program),
      (∀ x y : List ℤ, RASP.Outputs P' x y ↔ RAM.Outputs P x y) ∧
      ∀ n : ℕ, RASP.timeComplexity cc P' size n ≤ (k : ℕ∞) * RAM.timeComplexity cc P size n := by sorry

end AHU.Models
