-- Prove2me | Theorems.hex_b4.hex_25.Thm_RSGPaper_thm_5_3_chart_recognition
-- name    : RSGPaper.thm_5_3_chart_recognition
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:41:17.174158+00:00
-- url     : https://prove2.me/theorems/b4256fe1-e238-505c-8b32-27ac25a448f8
-- title:
--   Recognition in a supplied binary chart in time $2^{O((d+1)^2r^2)}n^{O(1)}$
-- statement:
--   For edge-only and for full systems there is a constant $C$ and a deterministic algorithm with the following property. Given a connected graph $G$ on $n\ge2$ vertices together with a binary chart $V\cong\mathbb F_2^d\times\mathbb F_2^r$, it decides whether $G$ has a system of the given kind all of whose witnesses are allowed by the chart, within
--   $$2^{C(d+1)^2r^2}\,(n+1)^{C}$$
--   steps.
--
--   A system has its witness group as a support, so this is recognition of a compatible support inside the chart. When the chart allows every automorphism of $G$ it is ordinary recognition.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 5.3, second part (p. 10)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

open RSGRecognition

namespace RSGPaper

theorem thm_5_3_chart_recognition (k : IndexKind) (hk : k ≠ IndexKind.vertex) :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n →
          (dec (chartInstanceWord G adj ch) = true ↔
            ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ ∀ a, InChart ch (σ a).val) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * ((n : ℝ) + 1) ^ C) := by sorry

end RSGPaper
