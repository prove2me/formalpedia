-- Prove2me | Theorems.hex_a8.hex_aa.Thm_ProperEqExtensive_L56_box_system
-- name    : ProperEqExtensive.L56.box_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:16:12.545643+00:00
-- url     : https://prove2.me/theorems/a8aa5550-2cb0-5409-91cd-8efab5cd6c6c
-- title:
--   Fixed points of a parametrized circuit in a grid cell form one quartic hypersurface
-- statement:
--   Let $F$ be an arithmetic circuit with gates $+,-,\times,\max,\min$ and rational constants, with $1+n$ inputs $(\varepsilon,v_1,\dots,v_n)$ and $n$ outputs. Fix an integer $M\ge1$ and grid indices $j_1,\dots,j_n\in\{0,\dots,M\}$, defining the cell
--
--   $$
--   B=\{v\in[0,1]^n:\ |v_i-j_i/M|\le 1/M\ \text{for all } i\}.
--   $$
--
--   There is a constant $c$ such that one can find a polynomial $Q\in\mathbb Z[X_0,\dots,X_k]$ of total degree at most $4$, with coefficients of absolute value below $2^\tau$ and
--
--   $$
--   k+\tau\le c\,(|F|+\operatorname{size}(M)+1)^c ,
--   $$
--
--   where $|F|$ is the length of the encoding of $F$, with the following properties.
--
--   1. **Soundness.** Every real zero $x$ of $Q$ gives a solution: $0<x_0\le1$, the coordinates $x_1,\dots,x_n$ lie in $B$, and $(x_1,\dots,x_n)$ is a fixed point of $F(x_0,\cdot)$. Moreover a designated coordinate $x_t$ satisfies $x_t\,x_0=1$, and every other coordinate is bounded by a constant $R$ independent of the zero.
--   2. **Completeness.** Every fixed point $v\in B$ of $F(\varepsilon,\cdot)$ with $0<\varepsilon\le1$ extends to a zero $x$ of $Q$ with $x_0=\varepsilon$ and $x_i=v_i$ for $1\le i\le n$.
--
--   The proof of Lemma 5.6 writes the fixed-point condition as a polynomial system in the gate values. Here $\max$ and $\min$ gates are expressed through an auxiliary variable $r=|a-b|$ with $r=s^2$ and $r^2=(a-b)^2$. Interval constraints become squares of slack variables, $\varepsilon$ gets an inverse variable, and $Q$ is the sum of squares of the resulting quadratic equations. Together with the minimum-coordinate bound this yields the doubly exponential threshold of Lemma 5.6.
--
--   **Formalization Note** Coordinates of a zero are read as an input assignment $\mathbb N\to\mathbb R$ (indices beyond $k$ read as $0$); input $0$ of the circuit is $x_0=\varepsilon$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.6, p. 15: encoding of the circuit fixed points as a polynomial system

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem box_system : ∃ c : ℕ, ∀ (F : Circuit) (n M : ℕ) (j : ℕ → ℕ),
    F.HasShape (1 + n) n → 1 ≤ M → (∀ i, i < n → j i ≤ M) →
    ∃ (k τ : ℕ) (Q : MvPolynomial (Fin (k + 1)) ℤ),
      n < k + 1 ∧ 1 ≤ τ ∧ k + τ ≤ c * ((encCircuit F).length + Nat.size M + 1) ^ c ∧
      Q.totalDegree ≤ 4 ∧ (∀ m, |Q.coeff m| < 2 ^ τ) ∧
      (∃ (it : Fin (k + 1)) (R : ℝ), ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 →
        (0 < x 0 ∧ x 0 ≤ 1 ∧
          (∀ i, i < n →
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧
            |(fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) - (j i : ℝ) / M| ≤ 1 / M) ∧
          ∀ o, o < n → F.outVal (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) o =
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + o)) ∧
        x it * x 0 = 1 ∧ ∀ i, i ≠ it → |x i| ≤ R) ∧
      ∀ (ε : ℝ) (v : ℕ → ℝ), 0 < ε → ε ≤ 1 →
        (∀ i, i < n → v (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧ |v (1 + i) - (j i : ℝ) / M| ≤ 1 / M) →
        (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
        ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧ x 0 = ε ∧
          ∀ i (h : 1 + i < k + 1), i < n → x ⟨1 + i, h⟩ = v (1 + i) := by sorry

end ProperEqExtensive.L56
