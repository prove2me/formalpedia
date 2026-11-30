-- Prove2me | Theorems.hex_8d.hex_22.Thm_SparseRatInterp_claim_2_11
-- name    : SparseRatInterp.claim_2_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:05:06.455779+00:00
-- url     : https://prove2.me/theorems/8d221a09-e321-5183-b078-b9ee84afcb70
-- title:
--   Claim 2.11 — the factorization of the normalization $\tilde f(y,x)=f(yf_0,x)/f_0$
-- statement:
--   Let $f=\sum_{i=0}^{d}f_i(x)x_0^i\in F[x_0,x]$ with $x_0\nmid f$ (that is, $f_0\ne0$) and let
--
--   $$
--   \tilde f(y,x)=f(yf_0,x)/f_0=1+\sum_{i=1}^{d}f_i(x)f_0^{\,i-1}(x)\,y^i
--   $$
--
--   be its normalization. Suppose $f=\prod_i h_i$ is the factorization of $f$ into irreducible factors $h_i=\sum_{j=0}^{d_i}c_{i,j}x_0^j$. Then
--
--   $$
--   \tilde f=\prod_i\tilde h_i,\qquad \tilde h_i=\sum_{j=0}^{d_i}\frac{c_{i,j}}{c_{i,0}}f_0^{\,j}y^j .
--   $$
--
--   The factors $\tilde h_i$ with $d_i>0$ are irreducible (and $\tilde h_i=1$ when $d_i=0$), so this is the factorization of $\tilde f$ into non-unit factors. Moreover every factor $\sum_j\zeta_jx_0^j$ of $f$, irreducible or not, corresponds to the factor $\sum_j\frac{\zeta_j}{\zeta_0}f_0^{\,j}y^j$ of $\tilde f$.
--
--   **Formalization Note** Polynomials of $F[x_0,x]$ are elements of `Polynomial (MvPolynomial (Fin n) F)`, and $\tilde f$ is the published `revNormalize f`. The quotient $\tilde h$ is characterized without division: $c_0\cdot\tilde h=h(f_0\,y)$, where $c_0$ is the free term of $h$. The first conjunct is the defining identity $f_0\cdot\tilde f=f(f_0\,y)$, which also gives blackbox access to $\tilde f$ from blackbox access to $f$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Definition 2.10 and Claim 2.11, p. 9 ([CS26b, Definition 2.4, Claim 2.5])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem claim_2_11 {F : Type} [Field F] (n : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) (hf0 : f.coeff 0 ≠ 0)
    (N : ℕ) (h : Fin N → Polynomial (MvPolynomial (Fin n) F))
    (hirr : ∀ i, Irreducible (h i)) (hprod : f = ∏ i, h i) :
    Polynomial.C (f.coeff 0) * revNormalize f =
        f.comp (Polynomial.C (f.coeff 0) * Polynomial.X) ∧
    (∃ ht : Fin N → Polynomial (MvPolynomial (Fin n) F),
      (∀ i, Polynomial.C ((h i).coeff 0) * ht i =
          (h i).comp (Polynomial.C (f.coeff 0) * Polynomial.X)) ∧
      revNormalize f = ∏ i, ht i ∧
      (∀ i, 0 < (h i).natDegree → Irreducible (ht i)) ∧
      (∀ i, (h i).natDegree = 0 → ht i = 1)) ∧
    ∀ g : Polynomial (MvPolynomial (Fin n) F), g ∣ f →
      ∃ gt : Polynomial (MvPolynomial (Fin n) F),
        Polynomial.C (g.coeff 0) * gt = g.comp (Polynomial.C (f.coeff 0) * Polynomial.X) ∧
        gt ∣ revNormalize f := by sorry

end SparseRatInterp
