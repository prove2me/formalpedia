-- Prove2me | Theorems.hex_68.hex_b2.Thm_SparseRatInterp_lemma_3_1
-- name    : SparseRatInterp.lemma_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:08:27.665772+00:00
-- url     : https://prove2.me/theorems/68b2ffa3-6b56-4af7-9824-f6133053a8d3
-- title:
--   Lemma 3.1 (coprimality certificate) — a non-zero $\Phi(x)$ with $\le s^{2\delta}$ monomials and individual degree $\le 2\delta d$ whose non-vanishing preserves $\gcd_u=1$
-- statement:
--   Let $E$ be any field, and let $f_1,\dots,f_N\in E[x,u]$ each have at most $s$ monomials and individual degree at most $d$. Suppose their joint gcd in $E(x)[u]$ is $1$, and let $\delta=\max_j\deg_uf_j\ge1$. Then there is a non-zero $\Phi(x)\in E[x]$ with at most $s^{2\delta}$ monomials and individual degree at most $2\delta d$ such that every substitution of the $x$ variables into a field which keeps $\Phi$ non-zero preserves the trivial joint gcd in $u$.
--
--   **Formalization Note** $E[x,u]$ is `MvPolynomial (Fin (n+1)) E` with $u$ the variable $0$, viewed in $E[x][u]$ through `finSuccEquiv`. A substitution into a field $L$ is a ring homomorphism $\sigma:E[x]\to L$; the conclusion is that the polynomials $\sigma(f_j)\in L[u]$ have no common non-unit divisor whenever $\sigma(\Phi)\ne0$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_3_1 {E : Type} [Field E] (n s d N : ℕ)
    (f : Fin N → MvPolynomial (Fin (n + 1)) E) (hf : ∀ j, InP s d (f j))
    (hgcd : ∀ c : Polynomial (FractionRing (MvPolynomial (Fin n) E)),
      (∀ j, c ∣ (finSuccEquiv E n (f j)).map
        (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) →
      IsUnit c)
    (δ : ℕ) (hδ : δ = Finset.univ.sup fun j => (finSuccEquiv E n (f j)).natDegree)
    (hδ1 : 1 ≤ δ) :
    ∃ Φ : MvPolynomial (Fin n) E, Φ ≠ 0 ∧ IsSparse (s ^ (2 * δ)) Φ ∧ IndDegLE (2 * δ * d) Φ ∧
      ∀ (L : Type) [Field L] (σ : MvPolynomial (Fin n) E →+* L), σ Φ ≠ 0 →
        ∀ c : Polynomial L, (∀ j, c ∣ (finSuccEquiv E n (f j)).map σ) → IsUnit c := by sorry

end SparseRatInterp
