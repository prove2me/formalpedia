-- Prove2me | Theorems.hex_97.hex_bf.Thm_SparseRatInterp_theorem_5_4
-- name    : SparseRatInterp.theorem_5_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:29:46.006563+00:00
-- url     : https://prove2.me/theorems/97bf68ff-8b40-5fbb-b0d2-f754f377e793
-- title:
--   Theorem 5.4 — testing $f\mid g$ for two products of $\ell$ polynomials of $\mathcal P(n,s,d)$ in time $\mathrm{poly}(n,(d^2)!,s^{d^3},\ell)$
-- statement:
--   There is a deterministic $\mathrm{poly}(n,(d^2)!,s^{d^3},\ell)$-time algorithm that, given blackbox access to two polynomials $f,g$, each a product of $\ell$ polynomials in $\mathcal P(n,s,d)$, decides whether $f\mid g$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; blackbox $0$ is $f$ and blackbox $1$ is $g$, the factors are non-zero, the inputs are $n,s,d,\ell$, and word cell $0$ holds $1$ at halting exactly when $f\mid g$. The step bound is $C(n+(d^2)!+s^{d^3}+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 5.4, p. 17 ([CS26b, Theorem 4.14])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_5_4 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ p p' : Fin ℓ → MvPolynomial (Fin n) K,
        (∀ r, p r ∈ classP s d) → (∀ r, p' r ∈ classP s d) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox ![∏ r, p r, ∏ r, p' r]) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        ((res.wm 0).toNat = 1 ↔ (∏ r, p r) ∣ ∏ r, p' r) := by sorry

end SparseRatInterp
