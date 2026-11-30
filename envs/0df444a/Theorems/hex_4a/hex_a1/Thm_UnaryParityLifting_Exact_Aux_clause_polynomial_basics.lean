-- Prove2me | Theorems.hex_4a.hex_a1.Thm_UnaryParityLifting_Exact_Aux_clause_polynomial_basics
-- name    : UnaryParityLifting.Exact.Aux.clause_polynomial_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:21.364055+00:00
-- url     : https://prove2.me/theorems/4aa134a8-fa0a-43c0-981c-2fc51054b501
-- title:
--   The falsification polynomial of a clause
-- statement:
--   For an ordinary clause $C=\bigvee_{i\in P}x_i\vee\bigvee_{j\in M}\neg x_j$, its falsification polynomial is (2.1)
--   $$\overline C(x)=\prod_{i\in P}(1-x_i)\prod_{j\in M}x_j .$$
--   Then:
--
--   1. if $C$ contains no complementary pair of literals, $\overline C$ is multilinear;
--   2. the total degree of $\overline C$ is at most the number $|C|$ of literals;
--   3. for every $x\in\{0,1\}^V$, $\overline C(x)$ equals $1$ if $x$ falsifies every literal of $C$ and $0$ otherwise.
--
--   In particular the empty clause has $\overline C\equiv1$.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.6, equation (2.1)

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem clause_polynomial_basics {V : Type*} [Fintype V] [DecidableEq V]
    (C : LiftSAParity.Clause V) :
    (NoTautology C → Multilinear (clausePolynomial C)) ∧
    (clausePolynomial C).totalDegree ≤ C.card ∧
    ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) (clausePolynomial C) =
      clauseIndicator C x := by sorry

end UnaryParityLifting.Exact.Aux
