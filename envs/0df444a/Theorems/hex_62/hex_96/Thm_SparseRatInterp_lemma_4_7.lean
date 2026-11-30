-- Prove2me | Theorems.hex_62.hex_96.Thm_SparseRatInterp_lemma_4_7
-- name    : SparseRatInterp.lemma_4_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T15:02:15.121348+00:00
-- url     : https://prove2.me/theorems/629653e2-938c-5136-80a7-689073fe84ce
-- title:
--   Lemma 4.7 — the logarithmic derivative $L_i(z)=(\partial_{x_i}b)(\Gamma(z))/B(z)$ from the blackboxes in time $\mathrm{poly}(N,\delta)$
-- statement:
--   Let $b,a_1,\dots,a_N\in\mathcal P(n,s,d)$ with $b\ne0$ and $\gcd(b,a_1,\dots,a_N)=1$; let $m,\Gamma$ be as in (4), $B(z)=b(\Gamma(z))$ and $\delta=(3m+n)nd$. Given blackbox access to $a_1/b,\dots,a_N/b$, for each $1\le i\le n$ one can compute the rational function
--
--   $$
--   L_i(z)=\frac{(\partial_{x_i}b)(\Gamma(z))}{B(z)}\in F(z)
--   $$
--
--   in time $\mathrm{poly}(N,\delta)$, as a quotient of two polynomials of degree at most $2\delta$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $\Gamma$ is `ksGenE e n m`. The inputs are $n,s,d,N$ and the index $i$; the output is a list $[U,V]$ of polynomials in the four seed variables with $V\ne0$, $U\cdot B=V\cdot(\partial_{x_i}b)(\Gamma)$ and $\deg U,\deg V\le2\delta$. The step bound is $C(N+\delta+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.7, p. 15

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_7 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d N : ℕ),
      (Infinite K ∨ C * (N + paramDelta n s d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (N + paramDelta n s d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) K) (b : MvPolynomial (Fin n) K),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∀ i : Fin n,
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox a b) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ), ((i : ℕ) : ℤ)])
          (loadFields ([] : List K)) = some res ∧
        T ≤ C * (N + paramDelta n s d + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ U V : MvPolynomial (Fin 4) K,
          decodePolys 4 res.wm res.fm (outPtr res.wm) = [U, V] ∧
          V ≠ 0 ∧
          U * bind₁ (ksGenE e n (paramM n s d)) b =
            V * bind₁ (ksGenE e n (paramM n s d)) (pderiv i b) ∧
          U.totalDegree ≤ 2 * paramDelta n s d ∧
          V.totalDegree ≤ 2 * paramDelta n s d := by sorry

end SparseRatInterp
