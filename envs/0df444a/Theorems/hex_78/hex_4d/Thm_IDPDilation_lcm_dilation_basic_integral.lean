-- Prove2me | Theorems.hex_78.hex_4d.Thm_IDPDilation_lcm_dilation_basic_integral
-- name    : IDPDilation.lcm_dilation_basic_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:05.497009+00:00
-- url     : https://prove2.me/theorems/784d2324-d79f-50fd-987e-b09bea75c586
-- title:
--   Dilating by $\mathrm{lcm}\{1,\dots,\lfloor(\sqrt m\Delta)^m\rfloor\}$ makes basic solutions integral
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ with $|A_{ij}|\le\Delta$ and $b\in\mathbb Z^m$. Let $A_{R,C}$ be a nonsingular $k\times k$ submatrix with $k\le m$ (rows $r_1,\dots,r_k$, columns $c_1,\dots,c_k$), and let $x\in\mathbb Q^k$ solve $\sum_jA_{r_ic_j}x_j=b_{r_i}$ for all $i$. Put $\Delta'=\max\{\Delta,1\}$ and
--
--   $$L=\big\lfloor(\sqrt m\,\Delta')^m\big\rfloor,\qquad M=\mathrm{lcm}\{1,2,\dots,L\}.$$
--
--   Then every coordinate of $M\,x$ is an integer:
--
--   $$M\,x\in\mathbb Z^k .$$
--
--   In Section 2.2 of Ligthart, this is why dilating $\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ by $\mathrm{lcm}\{1,2,\dots,\lfloor(\sqrt m\Delta)^m\rfloor\}$ yields an integral polyhedron. Every vertex is a basic solution whose denominators are at most $(\sqrt m\Delta)^m$, and every such denominator divides the lcm. A subsequent $n$-dilation then gives the integer decomposition property.
--
--   **Formalization Note** The vertex is represented by its basic subsystem; $\lfloor\cdot\rfloor$ is the natural-number floor and the lcm is taken over the integer interval $[1,L]$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Section 2.2, p. 8: '... each vertex of {x ∈ R^n_{≥0} : Ax = b} has rational coordinates with denominators that are bounded by (√m∆)^m. Therefore, dilating such polyhedron by a factor of lcm{1, 2, ..., ⌊(√m∆)^m⌋} yields an integral polyhedron.'

import Mathlib

open Matrix

namespace IDPDilation

theorem lcm_dilation_basic_integral {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (hk : k ≤ m) (hdet : (A.submatrix r c).det ≠ 0) (x : Fin k → ℚ)
    (hx : ∀ i, ∑ j, (A (r i) (c j) : ℚ) * x j = b (r i)) :
    ∀ j, ∃ z : ℤ,
      (((Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id : ℕ) : ℚ) * x j = z := by sorry

end IDPDilation
