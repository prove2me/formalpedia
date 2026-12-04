-- Prove2me | Theorems.hex_d1.hex_ee.Thm_VecBalPoly_alg22_ram_polytime
-- name    : VecBalPoly.alg22_ram_polytime
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T08:30:15.247479+00:00
-- url     : https://prove2.me/theorems/d1ee3555-8ddb-5c59-9f48-b795d2b70bf7
-- title:
--   Theorem 1.1 (running time) — Algorithm 2.2 in polynomially many unit-cost real-RAM steps
-- statement:
--   There is one admissible program $P$ of the unit-cost real RAM (rational literals; addition, subtraction, multiplication, division and comparison of reals; no square root and no random draw) and constants $C,k$, fixed before the instance, such that for all $m,n\ge1$, every $A\in\mathbb R^{m\times n}$ whose columns have Euclidean norm at most $1$, and every tape, $P$ run on the input $(m,n,A)$ (entries row by row) halts at a step $t$ with
--   $$t+1\le C\,(m+n+2)^k,$$
--   every executed instruction counted, and its first $n$ output cells hold an output of Algorithm 2.2 on $A$ (all $+1$ when $n\le K$; otherwise the rounding of the last state of a complete run whose directions meet the conclusion of Lemma 2.1).
--
--   The paper says of Theorem 1.1's algorithm, which is Algorithm 2.2 followed by its final rounding: "The algorithm has polynomial running time in the unit-cost real-RAM model." (p. 1). Proposition 2.3 (p. 6) bounds the number of real operations; this statement bounds all steps, index bookkeeping included.
--
--   **Formalization Note.** This is the running-time part of Theorem 1.1 stated for the output of Algorithm 2.2, so that `VecBalPoly.theorem_1_1` follows from it with Lemma 3.1 and Proposition 5.1 (the discrepancy bound for that output). The machine, the input layout and the admissibility condition are those of the mission's definitions, as in `VecBalPoly.theorem_1_1` and `VecBalPoly.proposition_2_3`.
-- source:
--   S. Guo, E. X. Fang, J. Lu, Vector Balancing in Polynomial Time, arXiv:2609.23540, Theorem 1.1, p.1 (PDF p.2), and Proposition 2.3, p.6 (PDF p.7)

import Mathlib
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM
import Definitions.hex_19.hex_f6.Def_VecBalPoly_Admissible
import Definitions.hex_88.hex_26.Def_VecBalPoly_layout
import Definitions.hex_41.hex_f0.Def_VecBalPoly_Alg22Output

namespace VecBalPoly

theorem alg22_ram_polytime :
    ∃ P : MatMulTimeLP.Program, Admissible P ∧ ∃ C k : ℕ,
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) →
      ∀ ω : MatMulTimeLP.Tape, ∃ t : ℕ, MatMulTimeLP.HaltsAt P (layout m n A) ω t ∧
        t + 1 ≤ C * (m + n + 2) ^ k ∧
        Alg22Output A (MatMulTimeLP.outputAt P (layout m n A) ω t n) := by sorry

end VecBalPoly
