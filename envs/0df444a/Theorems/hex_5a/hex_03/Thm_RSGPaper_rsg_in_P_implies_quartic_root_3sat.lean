-- Prove2me | Theorems.hex_5a.hex_03.Thm_RSGPaper_rsg_in_P_implies_quartic_root_3sat
-- name    : RSGPaper.rsg_in_P_implies_quartic_root_3sat
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T00:24:55.769936+00:00
-- url     : https://prove2.me/theorems/5a0360f8-d55d-5c69-af2b-d96df7ea6221
-- title:
--   Polynomial-time RSG recognition gives a $2^{O(s^{1/4})}$-time 3-SAT algorithm
-- statement:
--   Let $\mathrm{RSG}$ be the language of encodings of finite simple graphs admitting a full Riemannian system, that is, vertex and edge witnesses $(s_a)_{a\in V\sqcup E}$ satisfying the Loos law $s_{s_a(b)}=s_as_bs_a^{-1}$. For a $3$-CNF formula let $s$ be the number of its variables plus the number of its clauses.
--
--   If $\mathrm{RSG}$ is decidable in deterministic polynomial time, then there is a constant $C$ and a deterministic algorithm deciding satisfiability of $3$-CNF formulas within
--   $$2^{C\,(s+1)^{1/4}}\cdot(|w|+1)^{C}$$
--   steps on every input word $w$.
--
--   This is the mission's goal: polynomial-time recognition of Riemannian symmetric graphs would give a subexponential $2^{O(s^{1/4})}$ algorithm for $3$-SAT and refute the Satisfiability Hypothesis. The complexity of unrestricted RSG recognition remains open.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Section 5.1, remark after Corollary 5.4 (p. 11)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

open RSGRecognition

namespace RSGPaper

theorem rsg_in_P_implies_quartic_root_3sat :
    InP rsgLanguage → ThreeSATInTimeExp (1 / 4) := by sorry

end RSGPaper
