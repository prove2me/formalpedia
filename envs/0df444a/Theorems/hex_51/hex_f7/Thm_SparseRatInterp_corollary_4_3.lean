-- Prove2me | Theorems.hex_51.hex_f7.Thm_SparseRatInterp_corollary_4_3
-- name    : SparseRatInterp.corollary_4_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:49.031541+00:00
-- url     : https://prove2.me/theorems/51f7c939-a039-56fc-99c0-fe9e703cf2b6
-- title:
--   Corollary 4.3 — polynomials $C_i$ with $b(R_i(y,z,u))=h_i(y,z)\,C_i(y,z,u)$ in $\mathrm{poly}(N,\delta)$ operations
-- statement:
--   Let $b,a_1,\dots,a_N\in\mathcal P(n,s,d)$ with $b\ne0$ and $\gcd(b,a_1,\dots,a_N)=1$, let $m$ be as in (4) and $\delta=(3m+n)nd$. Given blackbox access to $a_1/b,\dots,a_N/b$, one can learn polynomials $C_i(y,z,u)$, $1\le i\le n$, such that
--
--   $$
--   b(R_i(y,z,u))=h_i(y,z)\,C_i(y,z,u)
--   $$
--
--   for some polynomials $h_i(y,z)$. The running time is $\mathrm{poly}(N,\delta)$ field operations and blackbox queries.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $R_i$ is `hybRE e n m i`. The output is a list of $n$ polynomials in $9$ variables, with $u$ the variable $0$ and $(y,z)$ the variables $1,\dots,8$ (`finSuccEquiv`). The step bound is $C(N+\delta+n+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Corollary 4.3, p. 13

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem corollary_4_3 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d N : ℕ),
      (Infinite K ∨ C * (N + paramDelta n s d + n + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (N + paramDelta n s d + n + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) K) (b : MvPolynomial (Fin n) K),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox a b) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (N + paramDelta n s d + n + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ L : List (MvPolynomial (Fin 9) K),
          decodePolys 9 res.wm res.fm (outPtr res.wm) = L ∧ L.length = n ∧
          ∀ i : Fin n, ∃ h : MvPolynomial (Fin 8) K,
            MvPolynomial.aeval (hybRE e n (paramM n s d) i) b =
              Polynomial.C h * finSuccEquiv K 8 (L.getD (i : ℕ) 0) := by sorry

end SparseRatInterp
