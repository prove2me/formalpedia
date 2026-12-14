-- Prove2me | Theorems.hex_ce.hex_51.Thm_BrownOzawa_cstarMatrix_nonneg_iff
-- name    : BrownOzawa.cstarMatrix_nonneg_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:03:06.700878+00:00
-- url     : https://prove2.me/theorems/ce5129e1-55c7-5002-92d9-8ebe5a15e2fe
-- title:
--   Positivity in $M_k(M_n(\mathbb C))$ is positivity of the quadratic form on $\mathbb C^{k}\otimes\mathbb C^n$
-- statement:
--   Let $k$ and $n$ be finite index types and $X=[X_{pq}]\in M_k(M_n(\mathbb C))$, where each block $X_{pq}\in M_n(\mathbb C)$ has entries $X_{pq,ij}$. Then $X$ is positive in the C$^*$-algebra $M_k(M_n(\mathbb C))$ if and only if
--   $$\sum_{p,q}\sum_{i,j}\overline{v_{p,i}}\;X_{pq,ij}\;v_{q,j}\ \ge 0\qquad\text{for every } v=(v_{p,i})\in\mathbb C^{k\times n}.$$
--
--   This identifies the C$^*$-order on $M_k(M_n(\mathbb C))$ with positive semidefiniteness on $M_{kn}(\mathbb C)$. It is used to test complete positivity of maps into matrix algebras (Proposition 1.5.14).
--
--   **Formalization Note** $M_k(M_n(\mathbb C))$ is `CStarMatrix k k (CStarMatrix n n ℂ)` with its C$^*$-algebra order, and “$\ge0$” on the right is the order on $\mathbb C$ (real and nonnegative).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, auxiliary lemma for the proof of Proposition 1.5.14, p. 16 (standard identification M_k(M_n(C)) = M_kn(C)). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

section
open BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

theorem BrownOzawa.cstarMatrix_nonneg_iff (X : CStarMatrix k k (CStarMatrix n n ℂ)) :
    0 ≤ X ↔ ∀ v : k → n → ℂ,
      0 ≤ ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * X p q i j * v q j := by sorry
