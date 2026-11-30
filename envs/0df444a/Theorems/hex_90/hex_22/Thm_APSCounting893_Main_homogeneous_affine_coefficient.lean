-- Prove2me | Theorems.hex_90.hex_22.Thm_APSCounting893_Main_homogeneous_affine_coefficient
-- name    : APSCounting893.Main.homogeneous_affine_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:59:56.773079+00:00
-- url     : https://prove2.me/theorems/9022ff0b-fd6d-5929-94e8-09aadbdebbdc
-- title:
--   Single coefficient lookup after affine specialization of a homogeneous form
-- statement:
--   Let $R$ be a commutative ring and let $P\in R[X_0,\ldots,X_n]$ be homogeneous of degree $d$. Put $p(X_0,\ldots,X_{n-1})=P(X_0,\ldots,X_{n-1},1)$. For a nonnegative exponent vector $e$ on the first $n$ coordinates, write $|e|$ for its total weight. Then
--   $$[X^e]p=\begin{cases}[X^e X_n^{d-|e|}]P,&|e|\le d,\\0,&|e|>d.\end{cases}$$
--
--   Thus affine specialization of a homogeneous form needs a single original coefficient lookup rather than a sum over the eliminated exponent. This identity supplies the coefficient interface for the homogeneous prefix systems in the recursive resultant construction, over arbitrary commutative coefficient rings.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Section 2 notation for dehomogenization, printed p. 9 (PDF p. 11), and the beginning of Section 5, printed p. 31 (PDF p. 33): the homogeneous prefix forms F_(i,j) and their affine specializations f_(i,j)=F_(i,j)(X_0,...,X_(j-1),1). The displayed coefficient formula is the direct coefficient identity for that specialization. https://arxiv.org/pdf/2602.17904. Used in the coefficient interface for STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.homogeneous_affine_coefficient {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (e : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i)) p).coeff e=
      if e.degree ≤ d then
        p.coeff (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree))
      else 0 := by sorry
