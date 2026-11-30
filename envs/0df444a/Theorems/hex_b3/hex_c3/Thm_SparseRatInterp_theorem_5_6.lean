-- Prove2me | Theorems.hex_b3.hex_c3.Thm_SparseRatInterp_theorem_5_6
-- name    : SparseRatInterp.theorem_5_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:41.70497+00:00
-- url     : https://prove2.me/theorems/b3c30c73-8feb-5b89-933f-ec66cd9025c8
-- title:
--   Theorem 5.6 (divisibility under a promise) — $\varphi\mid f\iff\varphi(\widehat R_i)\mid f(\widehat R_i)$ in $F(z)[u]$
-- statement:
--   Let $f=\prod_{r=1}^{\ell}h_r$, where the $h_r$ are non-zero polynomials in $\mathcal P(n,s,d)$, and let $\varphi\in\mathcal P(n,s,d)$ be non-constant. Suppose that either $\varphi\mid f$ or $\gcd(\varphi,f)=1$. Then, for any $x_i\in\mathrm{var}(\varphi)$,
--
--   $$
--   \varphi\mid f\iff\varphi(\widehat R_i)\mid f(\widehat R_i)\quad\text{in }F(z)[u],
--   $$
--
--   where $\widehat R_i$ is the substitution (5) with $m$ as in (4).
--
--   **Formalization Note** The prime is any prime in $[m,2m]$ and the nodes any distinct elements. $\varphi(\widehat R_i)$ and $f(\widehat R_i)$ are elements of $F[z][u]$ and divisibility is taken after base change to the fraction field of $F[z]$. The algorithmic sentence of the theorem is the separate statement `theorem_5_6_algorithm`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 5.6, p. 18

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_5_6 {F : Type} [Field F] (n s d ℓ q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (h : Fin ℓ → MvPolynomial (Fin n) F) (hh : ∀ r, h r ≠ 0 ∧ InP s d (h r))
    (φ : MvPolynomial (Fin n) F) (hφ : InP s d φ) (hφc : ∀ c : F, φ ≠ C c)
    (hprom : φ ∣ ∏ r, h r ∨ IsRelPrime φ (∏ r, h r))
    (i : Fin n) (hi : i ∈ φ.vars) :
    (φ ∣ ∏ r, h r) ↔
      (MvPolynomial.aeval (revGen n (paramM n s d) q α β i) φ).map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))) ∣
        (MvPolynomial.aeval (revGen n (paramM n s d) q α β i) (∏ r, h r)).map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))) := by sorry

end SparseRatInterp
