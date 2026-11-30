-- Prove2me | Theorems.hex_49.hex_a5.Thm_SparseRatInterp_lemma_4_5
-- name    : SparseRatInterp.lemma_4_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:13:07.498737+00:00
-- url     : https://prove2.me/theorems/49a56692-f45a-4cac-9aa1-734609d81280
-- title:
--   Lemma 4.5 — from $\tilde B=\lambda B$ and the blackboxes, $\lambda b,\lambda a_1,\dots,\lambda a_N$ in $\mathrm{poly}(n,N,d,m)$ operations
-- statement:
--   Let $b,a_1,\dots,a_N\in\mathcal P(n,s,d)$ with $b\ne0$ and $\gcd(b,a_1,\dots,a_N)=1$, and $B=b(\Gamma)$ with $m,\Gamma$ as in (4). Given an explicit polynomial $\tilde B=\lambda B$, for some $\lambda\in F^\times$, and blackbox access to the $a_j/b$, one can recover $\lambda b,\lambda a_1,\dots,\lambda a_N$ in $\mathrm{poly}(n,N,d,m)$ field operations and blackbox queries.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $\Gamma$ is `ksGenE e n m`. The input is $n,s,d,N$ and the list of terms of $\tilde B$; the output is the list $[\lambda b,\lambda a_1,\dots,\lambda a_N]$ with the same $\lambda$ as in the input. The step bound is $C(n+N+d+m+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.5, p. 14

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_5 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d N : ℕ),
      (Infinite K ∨ C * (n + N + d + paramM n s d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + N + d + paramM n s d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) K) (b : MvPolynomial (Fin n) K),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∀ lam : K, lam ≠ 0 →
      ∀ terms : List (K × (Fin 4 → ℕ)),
        IsSparseRep (MvPolynomial.C lam * bind₁ (ksGenE e n (paramM n s d)) b) terms →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox a b) T
          (loadWords w (sparseWords [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)] terms))
          (loadFields (sparseFields terms : List K)) = some res ∧
        T ≤ C * (n + N + d + paramM n s d + 2) ^ C ∧
        res.facCalls = 0 ∧
        decodePolys n res.wm res.fm (outPtr res.wm) =
          (MvPolynomial.C lam * b) :: List.ofFn fun j => MvPolynomial.C lam * a j := by sorry

end SparseRatInterp
