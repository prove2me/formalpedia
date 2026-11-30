-- Prove2me | Theorems.hex_65.hex_7d.Thm_SparseRatInterp_lemma_4_4
-- name    : SparseRatInterp.lemma_4_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:12.576303+00:00
-- url     : https://prove2.me/theorems/657dbfb5-46ed-4227-95c8-9e1f55511a6b
-- title:
--   Lemma 4.4 — an associate of $B(z)=b(\Gamma(z))$ from blackbox access to the $a_j/b$, in time $\mathrm{poly}(n,N,m)$
-- statement:
--   Let $b,a_1,\dots,a_N\in\mathcal P(n,s,d)$ with $b\ne0$ and $\gcd(b,a_1,\dots,a_N)=1$, and let $m,\Gamma$ be as in (4). Given blackbox access to the $a_j/b$ one can recover an associate polynomial $\tilde B=\lambda B$, $\lambda\ne0$, of $B(z)=b(\Gamma(z))$ in time $\mathrm{poly}(n,N,m)$. The argument works over arbitrary fields.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $\Gamma$ is `ksGenE e n m`. The output is a polynomial in the four seed variables stored at the address in word cell $0$. The step bound is $C(n+N+m+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.4, p. 14

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_4 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d N : ℕ),
      (Infinite K ∨ C * (n + N + paramM n s d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + N + paramM n s d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) K) (b : MvPolynomial (Fin n) K),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox a b) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + N + paramM n s d + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ lam : K, lam ≠ 0 ∧
          decodePoly 4 res.wm res.fm (outPtr res.wm) =
            MvPolynomial.C lam * bind₁ (ksGenE e n (paramM n s d)) b := by sorry

end SparseRatInterp
