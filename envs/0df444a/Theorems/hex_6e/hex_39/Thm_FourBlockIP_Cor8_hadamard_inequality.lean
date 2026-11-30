-- Prove2me | Theorems.hex_6e.hex_39.Thm_FourBlockIP_Cor8_hadamard_inequality
-- name    : FourBlockIP.Cor8.hadamard_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:30:53.922024+00:00
-- url     : https://prove2.me/theorems/6e39a6bb-7780-50bd-991b-d6e57d2c3fe5
-- title:
--   Hadamard's inequality $|\det A|\le\prod_i\|A_{i\cdot}\|_2$
-- statement:
--   Let $A\in\mathbb R^{n\times n}$ be a real square matrix with rows $A_{1\cdot},\dots,A_{n\cdot}$. Then
--
--   $$|\det A|\ \le\ \prod_{i=1}^n\|A_{i\cdot}\|_2=\prod_{i=1}^n\Big(\sum_{j=1}^n A_{ij}^2\Big)^{1/2}.$$
--
--   This is Hadamard's inequality: the volume of the parallelepiped spanned by the rows is at most the product of their lengths. In the proof of Corollary 8 of Koutecký–Lassota–Ligthart it is the 'Hadamard bound' that controls the subdeterminants of the constraint matrix, and hence the proximity radius used to tighten the variable bounds.
--
--   **Formalization Note** The case $n=0$ is included; both sides equal $1$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 15, proof of Corollary 8: 'The proximity bound from [CGST86, Theorem 1] ... implies that there exists an optimal solution x* to the 4-block IP satisfying ∥x* − y*∥∞ ≤ B, where B equals the number of variables p+tn times the maximum absolute value of a subdeterminant of A. The Hadamard bound shows that B ≤ (p+tn)·(√(p+tn)·∆)^{p+tn}.' The Hadamard bound used there is Hadamard's inequality (J. Hadamard, Résolution d'une question relative aux déterminants, Bull. Sci. Math. 17 (1893) 240–246).

import Mathlib

open Matrix

namespace FourBlockIP.Cor8

theorem hadamard_inequality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by sorry

end FourBlockIP.Cor8
