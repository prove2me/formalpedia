-- Prove2me | Theorems.hex_a0.hex_d1.Thm_IDPDilation_cramer_denominator_bound
-- name    : IDPDilation.cramer_denominator_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:51.137045+00:00
-- url     : https://prove2.me/theorems/a0d1f3dd-ffe8-5697-9d84-ca0f1fa4bdfa
-- title:
--   Cramer + Hadamard: basic solutions have denominators $\le(\sqrt m\,\Delta)^m$
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ with $|A_{ij}|\le\Delta$ and $b\in\mathbb Z^m$. Let $A_{R,C}$ be a $k\times k$ submatrix with $k\le m$, rows $r_1,\dots,r_k$ and columns $c_1,\dots,c_k$, and assume $\det A_{R,C}\neq0$. Let $x\in\mathbb Q^k$ solve the corresponding square system
--
--   $$\sum_{j=1}^kA_{r_i c_j}\,x_j=b_{r_i}\qquad(i=1,\dots,k).$$
--
--   Then there is a positive integer $d$ with $d\,x\in\mathbb Z^k$, and writing $\Delta'=\max\{\Delta,1\}$,
--
--   $$1\le d\le(\sqrt m\,\Delta')^m .$$
--
--   One can take $d=|\det A_{R,C}|$.
--
--   This is the statement of Section 2.2 of Ligthart that a combination of the Hadamard bound and Cramer's rule shows that each vertex of $\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ has rational coordinates with denominators bounded by $(\sqrt m\Delta)^m$. A vertex is the basic solution of such a square nonsingular subsystem, with all non-basic coordinates equal to $0$. Dilating the polyhedron by $\mathrm{lcm}\{1,\dots,\lfloor(\sqrt m\Delta)^m\rfloor\}$ therefore makes it integral.
--
--   **Formalization Note** The statement is phrased for the basic subsystem directly; the selections of rows and columns are arbitrary maps, and nonsingularity is the hypothesis $\det A_{R,C}\ne0$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Section 2.2, p. 8: 'A combination of the Hadamard bound and Cramer's rule shows that each vertex of {x ∈ R^n_{≥0} : Ax = b} has rational coordinates with denominators that are bounded by (√m∆)^m.'

import Mathlib

open Matrix

namespace IDPDilation

theorem cramer_denominator_bound {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (hk : k ≤ m) (hdet : (A.submatrix r c).det ≠ 0) (x : Fin k → ℚ)
    (hx : ∀ i, ∑ j, (A (r i) (c j) : ℚ) * x j = b (r i)) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (Real.sqrt m * (max Δ 1 : ℕ)) ^ m ∧
      ∃ z : Fin k → ℤ, ∀ j, (d : ℚ) * x j = z j := by sorry

end IDPDilation
