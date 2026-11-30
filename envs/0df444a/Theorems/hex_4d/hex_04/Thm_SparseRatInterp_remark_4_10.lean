-- Prove2me | Theorems.hex_4d.hex_04.Thm_SparseRatInterp_remark_4_10
-- name    : SparseRatInterp.remark_4_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:06.728507+00:00
-- url     : https://prove2.me/theorems/4d04e110-8a6e-5209-9b2e-390e34cc2b3e
-- title:
--   Remark 4.10 — the solution space of $\partial_\zeta P=L_\zeta P$ is still spanned by $B$ when $\operatorname{char}F>\delta$
-- statement:
--   Let $F$ have characteristic $p>\delta$, where $\delta=(3m+n)nd$ and $m,\Gamma,B=b(\Gamma)$ are as in Lemma 4.8, with $b\in\mathcal P(n,s,d)$ non-zero. Then uniqueness in Lemma 4.8 still holds: a polynomial $P\in F[z]$ of total degree at most $\delta$ satisfies
--
--   $$
--   \partial_\zeta P-L_\zeta P=0\qquad\text{for all }\zeta\in\{z_1,z_2,z_3,z_4\}
--   $$
--
--   if and only if $P=cB$ for some $c\in F$. Hence the algorithm of §4.1 works whenever $\operatorname{char}(F)>\delta$.
--
--   **Formalization Note** As in `lemma_4_8_system`, with the hypothesis `CharP F p`, $\delta<p$ in place of characteristic zero; the equations are stated with the denominator $B$ cleared.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Remark 4.10, p. 17

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem remark_4_10 {F : Type} [Field F] (p : ℕ) [CharP F p] (n s d q : ℕ)
    (hp : paramDelta n s d < p)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (hb : b ≠ 0) (hbP : InP s d b)
    (P : MvPolynomial (Fin 4) F) (hP : P.totalDegree ≤ paramDelta n s d) :
    (∀ ζ : Fin 4,
        bind₁ (ksGen n (paramM n s d) q α β) b * pderiv ζ P =
          P * ∑ i : Fin n, bind₁ (ksGen n (paramM n s d) q α β) (pderiv i b) *
            pderiv ζ (ksGen n (paramM n s d) q α β i)) ↔
      ∃ c : F, P = C c * bind₁ (ksGen n (paramM n s d) q α β) b := by sorry

end SparseRatInterp
