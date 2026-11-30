-- Prove2me | Theorems.hex_8b.hex_8a.Thm_RSGPaper_cor_5_4_transfer
-- name    : RSGPaper.cor_5_4_transfer
-- status  : Open
-- author  : @sirawit
-- created : 2026-11-28T23:54:10.97023+00:00
-- url     : https://prove2.me/theorems/8b8a1cd0-c654-5acb-ab47-0fc3a912b13a
-- title:
--   Faster RSG recognition transfers to subexponential 3-SAT
-- statement:
--   Fix $0<\varepsilon<4$. Suppose that RSG recognition is decidable, for some constant $C$, within
--   $$2^{C(\log_2(|w|+2))^{4-\varepsilon}}$$
--   steps on every input word $w$. Then $3$-SAT is decidable in time
--   $$2^{O\left(s^{\max\{1/4,\;1-\varepsilon/4\}}\right)}\cdot|w|^{O(1)},$$
--   where $s$ is the number of variables plus clauses.
--
--   This is the transfer of Corollary 5.4 for recognizers that are correct on all graphs; the paper's version only requires correctness on the outputs of the reduction of Theorem 5.2, even with automorphism generators supplied.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$. Measuring the recognizer by the input length $|w|$ instead of the order $n$ changes only constants, since $|w|=n^2+n+1$ for graph words.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Corollary 5.4, second sentence (p. 11)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base

open RSGRecognition

namespace RSGPaper

theorem cor_5_4_transfer (ε : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4) :
    (∃ C : ℕ, DecidesWithin rsgLanguage
        (fun w => (2 : ℝ) ^ ((C : ℝ) * Real.logb 2 ((w.length : ℝ) + 2) ^ (4 - ε)))) →
      ThreeSATInTimeExp (max (1 / 4) (1 - ε / 4)) := by sorry

end RSGPaper
