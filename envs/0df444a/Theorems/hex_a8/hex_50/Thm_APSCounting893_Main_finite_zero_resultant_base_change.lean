-- Prove2me | Theorems.hex_a8.hex_50.Thm_APSCounting893_Main_finite_zero_resultant_base_change
-- name    : APSCounting893.Main.finite_zero_resultant_base_change
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:03:43.952195+00:00
-- url     : https://prove2.me/theorems/a850e572-1bdb-5d51-a99e-7f6b1d8d6f30
-- title:
--   Actual finite-zero resultant product under injective coefficient base change
-- statement:
--   Let $R$ be a commutative ring with an injective homomorphism $\phi:R\to E$ into an algebraically closed field. Let $N\ge1$ and let $f_1,\ldots,f_N\in R[X_1,\ldots,X_N]$ have degree at most positive integers $d_i$. Suppose their images under $\phi$ have a finite actual affine zero set $Z\subset E^N$. For $\lambda\in R^N$, let
--   $$
--   \widehat f_i=f_i^h+\epsilon X_i^{d_i},\qquad
--   H_\lambda=T X_0^2-X_0\sum_{j=1}^N\lambda_jX_j+
--     \sum_{j=1}^N w^jX_j^2,
--   $$
--   and let $\mathcal R$ be the actual normalized homogeneous resultant of these forms. Then
--   $$
--   \phi\bigl(\mathrm{TC}_w\mathrm{TC}_{\epsilon}\mathcal R\bigr)
--   =a\prod_{z\in Z}\left(T-\sum_{j=1}^N\phi(\lambda_j)z_j\right)^{M_z},
--   \qquad a\ne0,\quad M_z>0.
--   $$
--   The coefficient map acts coefficientwise on the displayed polynomial. In particular $R$ may be a parameter ring $K[t]$ and $E$ the actual algebraic Laurent closure. This transports the finite-fiber resultant identity without assuming a factorization or discarding infinity contributions.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 5.2 and equation (5.4), printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf; normalized resultant coefficient universality and the finite-fiber product with its quadratic infinity filter.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.finite_zero_resultant_base_change
    (R E : Type) [CommRing R] [Field E] [IsAlgClosed E]
    (phi : R →+* E) (hPhi : Function.Injective phi) :
    ∀ (N : ℕ) (hN : 0 < N)
      (f : Fin N → MvPolynomial (Fin N) R)
      (d : Fin N → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin N → E))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (MvPolynomial.map phi (f i)) = 0})
      (lam : Fin N → R),
    ∃ (M : (Fin N → E) → ℕ) (a : E), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      MvPolynomial.map phi
        (trailingCoefficient (0 : Fin 2)
          (homogeneousResultant (Fin.lastCases 2 d)
            (Fin.lastCases
              (MvPolynomial.map
                (Polynomial.C : MvPolynomial (Fin 2) R →+* Polynomial (MvPolynomial (Fin 2) R))
                (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin (N+1)) ^ 2 -
                  MvPolynomial.X 0 * (∑ j : Fin N, MvPolynomial.C (MvPolynomial.C (lam j)) *
                    MvPolynomial.X j.succ) +
                  ∑ j : Fin N, MvPolynomial.C (MvPolynomial.X (0 : Fin 2) ^ (j.val+1)) *
                    MvPolynomial.X j.succ ^ 2))
              (fun i => MvPolynomial.map (Polynomial.mapRingHom
                (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
                (homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
                  MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)))).trailingCoeff) =
        (C a : MvPolynomial (Fin 2) E) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin N, phi (lam j) * z j)) ^ M z := by sorry
