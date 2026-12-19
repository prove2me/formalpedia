-- Prove2me | Theorems.hex_50.hex_7a.Thm_ProperEqExtensive_Sec22_pl_bit_bound
-- name    : ProperEqExtensive.Sec22.pl_bit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:52.104304+00:00
-- url     : https://prove2.me/theorems/507a96f8-25fa-57e8-a395-89eaf5b2a2e0
-- title:
--   Piecewise linear circuits on rational inputs: values $z/D^{j+1}$ with $|z|\le(2QD)^{j+1}$
-- statement:
--   Piecewise linear circuits can be evaluated efficiently: on rational inputs, their gate values have polynomially many bits.
--
--   Let $C$ be a well-formed arithmetic circuit with gates $+,-,\times,\max,\min$, inputs and rational constants that is piecewise linear in the sense of Section 2.2 of the source: every multiplication gate has a rational constant gate as one of its operands. Let $Q\ge1$ and $D\ge1$ be such that every rational constant $q$ of $C$ satisfies $|q|\le Q$ and $Dq\in\mathbb Z$. Let $r\in\mathbb Q^{\mathbb N}$ be a rational input with $|r_k|\le1$ and $Dr_k\in\mathbb Z$ for all $k$. Then for every gate index $j$ there is an integer $z_j$ with
--
--   $$
--   v_j(r)=\frac{z_j}{D^{\,j+1}},\qquad |z_j|\le (2QD)^{\,j+1},
--   $$
--
--   where $v_j(r)$ is the value of gate $j$ on input $r$ (and $v_j:=0$ if $j$ is not a gate index). In particular every gate value is a rational number whose numerator and denominator have $O\big(j\log(2QD)\big)$ bits, so the circuit can be evaluated exactly in polynomial time.
--
--   This is the remark of Section 2.2 that piecewise linearity "prohibit[s] repeated squaring, and thus allow[s] efficient computation of the resulting circuits". It is also why the PPAD problem of Definition 2.8 (exact fixed points of piecewise linear circuits) has efficiently representable inputs and outputs. The magnitude part is `ProperEqExtensive.Sec22.pl_value_bound`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): "both the multilinearity and piecewise linearity conditions prohibit repeated squaring, and thus allow efficient computation of the resulting circuits".

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem pl_bit_bound (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) := by sorry

end ProperEqExtensive.Sec22
