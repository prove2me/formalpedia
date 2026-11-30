-- Prove2me | Theorems.hex_bc.hex_a8.Thm_SparseRatInterp_theorem_2_3
-- name    : SparseRatInterp.theorem_2_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T21:24:09.1998+00:00
-- url     : https://prove2.me/theorems/bca8c2a7-9a3e-5f36-9e71-dace3e38726e
-- title:
--   Theorem 2.3 — deterministic multivariate factorization in $\mathrm{poly}((d+1)^n)$ operations and univariate factorizations of degree $\le d$
-- statement:
--   Let $K$ be a field with sufficiently many elements. There is a deterministic algorithm that, given an explicit non-zero polynomial $f\in K[x_1,\dots,x_n]$ of total degree at most $d$, outputs its factorization into irreducible polynomials: pairwise non-associate irreducible $g_1,\dots,g_r$ and multiplicities $e_1,\dots,e_r\ge1$ with
--
--   $$
--   f=c\,g_1^{e_1}\cdots g_r^{e_r},\qquad c\in K\setminus\{0\}.
--   $$
--
--   It performs $\mathrm{poly}((d+1)^n)$ field and word operations and calls to a univariate factorization oracle over $K$, each call on a polynomial of degree at most $d$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the step bound is $C((d+1)^n+n+2)^C$ and the field is assumed infinite or of size larger than this bound. The paper writes the running time as $\mathrm{poly}(d^n)\cdot T(d,B,F)$ with $T$ the cost of univariate factorization of degree-$d$ polynomials; $d^n$ is read as $(d+1)^n$ (as in Lemma 2.4), a `factor` call is one step, and every call has degree at most $d$ (`facMaxDeg ≤ d`). The statement quantifies over every valid factorization oracle. The input is the list of terms of $f$; the list of factors is stored at the address in word cell $0$ and the multiplicities in the word cells starting at the address in word cell $1$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 2.3, p. 7 (citing [Len85, Kal85b])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_2_3 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n d : ℕ),
      (Infinite K ∨ C * ((d + 1) ^ n + n + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 ((d + 1) ^ n + n + 2) ≤ w →
      ∀ fac : FactorOracle K, fac.Valid → ∀ e : ℕ → K, EnumOK e →
      ∀ f : MvPolynomial (Fin n) K, f ≠ 0 → f.totalDegree ≤ d →
      ∀ terms : List (K × (Fin n → ℕ)), IsSparseRep f terms →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fun _ _ => none) T
          (loadWords w (sparseWords [(n : ℤ), (d : ℤ)] terms))
          (loadFields (sparseFields terms : List K)) = some res ∧
        T ≤ C * ((d + 1) ^ n + n + 2) ^ C ∧
        res.facMaxDeg ≤ d ∧
        ∃ L : List (MvPolynomial (Fin n) K),
          decodePolys n res.wm res.fm (outPtr res.wm) = L ∧
          (∀ g ∈ L, Irreducible g) ∧
          L.Pairwise (fun g g' => ¬ Associated g g') ∧
          (∀ k : Fin L.length, 1 ≤ (res.wm ((res.wm 1).toInt + (k : ℕ))).toNat) ∧
          ∃ c : K, c ≠ 0 ∧
            f = MvPolynomial.C c * ∏ k : Fin L.length,
              L.get k ^ (res.wm ((res.wm 1).toInt + (k : ℕ))).toNat := by sorry

end SparseRatInterp
