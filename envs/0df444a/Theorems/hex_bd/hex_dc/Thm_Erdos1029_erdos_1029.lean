-- Prove2me | Theorems.hex_bd.hex_dc.Thm_Erdos1029_erdos_1029
-- name    : Erdos1029.erdos_1029
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T20:16:18.896554+00:00
-- url     : https://prove2.me/theorems/bddc372e-f4e4-57fa-88d7-d87bb3c6d95e
-- title:
--   Erdős Problem 1029: $R(k)/(k\,2^{k/2}) \to \infty$
-- statement:
--   For $k \in \mathbb{N}$, let $R(k)$ denote the **diagonal Ramsey number**: the least $n$ such that every red/blue colouring of the edges of the complete graph $K_n$ contains a monochromatic copy of $K_k$. Erdős Problem 1029 asks whether $R(k)$ grows strictly faster than $k\,2^{k/2}$, in the sense that
--
--   $$\frac{R(k)}{k\,2^{k/2}} \longrightarrow \infty \qquad (k \to \infty).$$
--
--   Equivalently, for every constant $C > 0$ one has $R(k) > C\,k\,2^{k/2}$ for all sufficiently large $k$. Erdős offered 100 USD for a proof and 1000 USD for a disproof, writing that he was sure the statement is true. The best known lower bound, due to Spencer (1975), gives only $R(k) \ge (1+o(1))\frac{\sqrt{2}}{e}\,k\,2^{k/2}$, so the problem asks to improve the constant $\frac{\sqrt{2}}{e}$ to an arbitrarily large one.
--
--   **Formalization Note.** The statement is expressed as `Tendsto ... atTop atTop` for the real-valued sequence $k \mapsto R(k)/(k\,2^{k/2})$, where $R(k)$ is the platform's `Erdos77.diagonalRamsey` (the same quantity denoted `SimpleGraph.diagonalRamsey` in the Formal Conjectures statement). The denominator is positive for $k \ge 1$; the value at $k=0$ is irrelevant to the limit.
-- source:
--   Erdős Problems #1029, https://www.erdosproblems.com/1029 (problem statement; [Er93, p.337]). Cf. Formal Conjectures, ErdosProblems/1029.lean, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1029.lean

import Mathlib
import Definitions.hex_05.hex_75.Def_Erdos77_diagonal_ramsey
open Filter

namespace Erdos1029
theorem erdos_1029 :
    Tendsto (fun k : ℕ ↦ (Erdos77.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) atTop atTop := by sorry
end Erdos1029
