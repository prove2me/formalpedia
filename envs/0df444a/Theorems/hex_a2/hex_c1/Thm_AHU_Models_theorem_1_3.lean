-- Prove2me | Theorems.hex_a2.hex_c1.Thm_AHU_Models_theorem_1_3
-- name    : AHU.Models.theorem_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:27.687261+00:00
-- url     : https://prove2.me/theorems/a2c1aa8c-3d9c-59b1-982c-6f1dce1d951b
-- title:
--   Theorem 1.3 — a language accepted by a multiplication- and division-free RAM program in logarithmic-cost time T(n) is accepted by a multitape Turing machine in time O(T(n)²)
-- statement:
--   Let $P$ be a RAM program that uses no MULT or DIV instruction, let the alphabet be $\{1,\dots,k\}$, and let $T:\mathbb N\to\mathbb N$ be such that on every input string of length $n$ (followed by the endmarker) $P$ halts with logarithmic cost at most $T(n)$. Let $L$ be the language accepted by $P$. Then there is a multitape Turing machine $M$, with finitely many states and tape symbols and input symbols $\{1,\dots,k\}$, that accepts exactly $L$ and halts on every input, and there are constants $C,N$ such that on every input of length $n\ge N$ it makes at most $C\,T(n)^2$ moves. That is, $L$ is of time complexity $O(T^2(n))$ on a multitape Turing machine.
--
--   Differences from the source:
--   - generalization: 'accepted by a RAM program of time complexity T(n)' (T(n) the maximum logarithmic cost over inputs of length n) → T : ℕ → ℕ any function with RAM.runTime .logarithmic P (inputTape w) ≤ T(|w|) for every input string w; reason: the conclusion O(T²) is monotone in T; taking T equal to the program's time complexity gives the book's statement
--   - encoding: a language over an alphabet whose symbols are represented by the integers 1, …, k, the input string followed by the endmarker 0 (p. 8) → w : List (Fin k), symbol a written as the integer a + 1, input tape inputTape w = map (· + 1) w ++ [0]; reason: Lean convention; the book's representation of an alphabet
--   - encoding: 'L is of time complexity at most O(T²(n)) on a multitape Turing machine': a multitape TM accepting L whose time complexity (maximum number of moves on inputs of length n, p. 30) is O(T²(n)), with O as on p. 2 (≤ c·f(n) for all but finitely many n) → ∃ m Q Γ (finite) and M : TM m (Fin k) Q Γ with M.language = RAM.language P k, halting on every input, ∃ C N, every input of length n ≥ N halts within C · T(n)² moves; reason: Lean convention; the time complexity is defined (the TM halts) on every input and bounded as the book's O requires
--   - reading: the book's TM (p. 27) does not say what happens when a head is to move left from the leftmost cell → such a move is not possible: the machine has no next move and halts; reason: Example 1.8 is designed so that this never happens; machines of either convention simulate each other with the same time, so the class of TMs available to the conclusion is unchanged
--   - encoding: multitape TM (Q, T, I, δ, b, q₀, q_f) with I ⊆ T, b ∈ T − I, δ a partial map on Q × Tᵏ, k tapes (p. 27) → structure TM m I Q Γ with an injective inp : I → Γ, blank ∉ range inp, δ : Q → (Fin m → Γ) → Option (…), 0 < m, Fintype Q and Fintype Γ; reason: Lean convention; the same machines
--   - reading: RAM conventions the book leaves open or states informally: undefined instructions (STORE =i, READ =i) 'may be considered equivalent to HALT', indirect addressing through j ≤ 0 (p. 7; the glyph is read as ≤ with the proof on p. 32, where a pointer register holding 0 halts) and division by zero halt (p. 7); nothing is said about reading past the last input square, a location counter outside the program, or the cost of the instruction at which the machine halts → each of these halts the machine; every executed instruction, the halting one included, is charged its Fig. 1.11 cost where that cost is defined and 1 (the cost of HALT) otherwise; labels are instruction indices; reason: the book's own rule 'undefined = HALT' extended to the remaining undefined situations; it changes costs by at most one unit per run and no input-output behaviour of a program that never meets them
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 1.3, p. 31

import Mathlib
import Definitions.hex_29.hex_5c.Def_AHU_Models_RAM
import Definitions.hex_1a.hex_0f.Def_AHU_Models_RAMLanguage
import Definitions.hex_88.hex_09.Def_AHU_Models_TuringMachine

namespace AHU.Models

/-- **Theorem 1.3** (Aho, Hopcroft & Ullman 1974, p. 31): let `L` be a language that is accepted
by a RAM program of time complexity `T(n)` under the logarithmic cost criterion. If the RAM
program uses no multiplications or divisions, then `L` is of time complexity at most `O(T²(n))`
on a multitape Turing machine.

The alphabet is `{1, …, k}` (p. 8), `L = RAM.language P k`. "`P` has time complexity `T(n)`"
is the hypothesis that on every input string of length `n` the program halts with logarithmic
cost at most `T(n)`. The conclusion gives a multitape Turing machine (with some number `m ≥ 1` of
tapes and finitely many states and tape symbols) accepting exactly `L`, halting on every input,
whose number of moves on inputs of length `n` is at most `C · T(n)²` for all but finitely many
`n` (the book's `O`, p. 2). -/
theorem theorem_1_3 {k : ℕ} (P : RAM.Program) (hP : RAM.NoMultDiv P) (T : ℕ → ℕ)
    (hT : ∀ w : List (Fin k),
      RAM.runTime .logarithmic P (RAM.inputTape w) ≤ (T w.length : ℕ∞)) :
    ∃ (m : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TM m (Fin k) Q Γ),
      M.language = RAM.language P k ∧
      ∃ C N : ℕ, ∀ w : List (Fin k), ∃ t : ℕ,
        M.HaltsIn w t ∧ (N ≤ w.length → t ≤ C * T w.length ^ 2) := by sorry

end AHU.Models
