-- Prove2me | Theorems.hex_55.hex_ca.Thm_SparseRatInterp_lemma_5_5
-- name    : SparseRatInterp.lemma_5_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:04.225027+00:00
-- url     : https://prove2.me/theorems/55ca3669-4b2a-5c5e-b5d0-2498b7df6ad1
-- title:
--   Lemma 5.5 (sparse divisibility) — testing $f\mid g$ for explicit $f,g\in\mathcal P(n,s,d)$ with $\mathrm{poly}(n,d,s^d)$ field operations
-- statement:
--   Let $f,g\in\mathcal P(n,s,d)$ be non-zero, where $n,s,d\ge1$. Given $f$ and $g$ explicitly, one can deterministically test whether $f\mid g$ using $\mathrm{poly}(n,d,s^d)$ field operations, over any field.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $f,g$ have coefficients in $F$ and the computation takes place over a field $K\supseteq F$ that is infinite or has more than $C(n+d+s^d+2)^C$ elements (as in the proof: "if $F$ is too small, we compute over an extension"). The input is $n,s,d$ and the lists of terms of $f$ and $g$; word cell $0$ holds $1$ at halting exactly when $f\mid g$ in $F[x]$. The step bound is $C(n+d+s^d+2)^C$ and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 5.5, p. 18 ([Vol17, Lemma 42])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_5_5 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n s d : ℕ),
      1 ≤ n → 1 ≤ s → 1 ≤ d →
      (Infinite K ∨ C * (n + d + s ^ d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + s ^ d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ f g : MvPolynomial (Fin n) F, f ≠ 0 → g ≠ 0 → InP s d f → InP s d g →
      ∀ tf tg : List (F × (Fin n → ℕ)), IsSparseRep f tf → IsSparseRep g tg →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fun _ _ => none) T
          (loadWords w ([(n : ℤ), (s : ℤ), (d : ℤ)] ++ polysWords [tf, tg]))
          (loadFields (polysFields [tf, tg] : List K)) = some res ∧
        T ≤ C * (n + d + s ^ d + 2) ^ C ∧
        res.facCalls = 0 ∧
        ((res.wm 0).toNat = 1 ↔ f ∣ g) := by sorry

end SparseRatInterp
