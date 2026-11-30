-- Prove2me | Theorems.hex_83.hex_a8.Thm_SparseRatInterp_theorem_5_6_algorithm
-- name    : SparseRatInterp.theorem_5_6_algorithm
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:05.929893+00:00
-- url     : https://prove2.me/theorems/83a8c10d-8b52-5710-b623-b98bc04b1e7c
-- title:
--   Theorem 5.6, algorithm — testing $\varphi\mid f$ under the promise with $\mathrm{poly}(n,d,s^d,\ell)$ field operations
-- statement:
--   Let $f=\prod_{r=1}^{\ell}h_r$ with the $h_r$ non-zero in $\mathcal P(n,s,d)$, and let $\varphi\in\mathcal P(n,s,d)$ be non-constant with either $\varphi\mid f$ or $\gcd(\varphi,f)=1$. Given $\varphi$ explicitly and blackbox access to $f$, one can test whether $\varphi\mid f$ deterministically using $\mathrm{poly}(n,d,s^d,\ell)$ field operations, in arbitrary characteristic.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the input is $n,s,d,\ell$ and the list of terms of $\varphi$; word cell $0$ holds $1$ at halting exactly when $\varphi\mid f$. The step bound is $C(n+d+s^d+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 5.6, p. 18

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_5_6_algorithm :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + s ^ d + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + s ^ d + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ h : Fin ℓ → MvPolynomial (Fin n) K, (∀ r, h r ≠ 0 ∧ InP s d (h r)) →
      ∀ φ : MvPolynomial (Fin n) K, InP s d φ → (∀ c : K, φ ≠ MvPolynomial.C c) →
        (φ ∣ ∏ r, h r ∨ IsRelPrime φ (∏ r, h r)) →
      ∀ tφ : List (K × (Fin n → ℕ)), IsSparseRep φ tφ →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => ∏ r, h r) T
          (loadWords w (sparseWords [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)] tφ))
          (loadFields (sparseFields tφ : List K)) = some res ∧
        T ≤ C * (n + d + s ^ d + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        ((res.wm 0).toNat = 1 ↔ φ ∣ ∏ r, h r) := by sorry

end SparseRatInterp
