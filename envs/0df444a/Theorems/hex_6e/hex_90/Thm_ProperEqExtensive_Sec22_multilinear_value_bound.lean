-- Prove2me | Theorems.hex_6e.hex_90.Thm_ProperEqExtensive_Sec22_multilinear_value_bound
-- name    : ProperEqExtensive.Sec22.multilinear_value_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:11.037139+00:00
-- url     : https://prove2.me/theorems/6e90cb30-93fd-5b88-8c1e-d08c972f2437
-- title:
--   Multilinear circuits have singly exponential values: $|v_j|\le(2Q)^{j+1}$
-- statement:
--   Multilinear arithmetic circuits cannot square repeatedly: every gate value is at most singly exponential in the circuit size.
--
--   Let $C$ be a well-formed arithmetic circuit with gates $g_0,g_1,\dots$ that is **multilinear** in the sense of Section 2.2 of the source: it uses only inputs, rational constants, $+$ and $\times$, and the two operands of every multiplication gate involve disjoint sets of inputs and rational constants (definition `ProperEqExtensive_MLPaper`). Let $Q\ge 1$ bound the absolute value of every rational constant occurring in $C$. Then for every input assignment $x$ with $|x_k|\le 1$ for all $k$, and every gate index $j$,
--
--   $$
--   |v_j(x)|\le (2Q)^{\,j+1},
--   $$
--
--   where $v_j(x)$ is the value of gate $g_j$ (and $v_j:=0$ if $j$ is not a gate index).
--
--   This makes precise the remark of Section 2.2 that "both the multilinearity and piecewise linearity conditions prohibit repeated squaring, and thus allow efficient computation of the resulting circuits": a general circuit with $n$ gates can compute $2^{2^{n}}$, while a multilinear circuit with constants bounded by $Q$ only produces values of bit length $O(n\log(2Q))$. The companion result for piecewise linear circuits is `ProperEqExtensive.Sec22.pl_value_bound`.
--
--   **Formalization Note** The hypothesis $|x_k|\le 1$ covers strategy profiles, whose coordinates lie in $[0,1]$. Gate values are read with `List.getD` and default $0$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): definition of multilinear circuits and the remark that multilinearity prohibits repeated squaring.

import Mathlib
import Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem multilinear_value_bound (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q)
    (inp : ℕ → ℝ) (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) := by sorry

end ProperEqExtensive.Sec22
