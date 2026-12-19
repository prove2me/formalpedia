-- Prove2me | Theorems.hex_a1.hex_78.Thm_ProperEqExtensive_Sec22_multilinear_bit_bound
-- name    : ProperEqExtensive.Sec22.multilinear_bit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:27.275147+00:00
-- url     : https://prove2.me/theorems/a1783698-efe7-5090-99a4-40f872190b70
-- title:
--   Multilinear circuits on rational inputs: values $z/D^{j+1}$ with $|z|\le(2QD)^{j+1}$
-- statement:
--   Multilinear circuits can be evaluated efficiently: on rational inputs, their gate values have polynomially many bits.
--
--   Let $C$ be a well-formed arithmetic circuit that is multilinear in the sense of Section 2.2 of the source (only inputs, rational constants, $+$ and $\times$; the operands of every multiplication involve disjoint sets of inputs and rational constants; definition `ProperEqExtensive_MLPaper`). Let $Q\ge1$ and $D\ge1$ be such that every rational constant $q$ of $C$ satisfies $|q|\le Q$ and $Dq\in\mathbb Z$. Let $r\in\mathbb Q^{\mathbb N}$ be a rational input with $|r_k|\le1$ and $Dr_k\in\mathbb Z$ for all $k$. Then for every gate index $j$ there is an integer $z_j$ with
--
--   $$
--   v_j(r)=\frac{z_j}{D^{\,j+1}},\qquad |z_j|\le (2QD)^{\,j+1},
--   $$
--
--   where $v_j(r)$ is the value of gate $j$ on input $r$ (and $v_j:=0$ if $j$ is not a gate index). In particular every gate value is a rational number whose numerator and denominator have $O\big(j\log(2QD)\big)$ bits, so the circuit can be evaluated exactly in polynomial time.
--
--   This is the remark of Section 2.2 that multilinearity "prohibit[s] repeated squaring, and thus allow[s] efficient computation of the resulting circuits". By contrast, a general circuit can produce $2^{2^n}$ with $n+1$ gates. The magnitude part is `ProperEqExtensive.Sec22.multilinear_value_bound`; the denominator part holds because each gate value times $D^{m(j)}$ is an integer, where $m(j)$ counts the earlier gates whose leaves are among those of gate $j$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): "both the multilinearity and piecewise linearity conditions prohibit repeated squaring, and thus allow efficient computation of the resulting circuits".

import Mathlib
import Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem multilinear_bit_bound (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) := by sorry

end ProperEqExtensive.Sec22
