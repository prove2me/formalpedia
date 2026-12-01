-- Prove2me | Theorems.hex_b6.hex_ad.Thm_APSCounting893_Main_auxiliary_generator_coefficient_dictionary
-- name    : APSCounting893.Main.auxiliary_generator_coefficient_dictionary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:01:03.730592+00:00
-- url     : https://prove2.me/theorems/b6ad7740-91a4-5352-b6ce-55b203f59eef
-- title:
--   The auxiliary input-form coefficient dictionary with polynomial generator coordinates
-- statement:
--   Let $R$ be a commutative ring, let $F_j\in R[x_1,\ldots,x_n]$, and describe the sampled normalization, direction and linear-form coefficients by actual polynomials $c_i(z),\alpha_i(z),\lambda_j(z)\in R[z]$. Lift the coefficients of $F$ by the constant inclusion into $R[z]$, and construct the actual auxiliary equations and infinity-filter quadratic from Sections 4–5.
--
--   The theorem gives the exact coefficient of each homogeneous monomial, each auxiliary monomial in $(\epsilon,w,t,T)$, and each generator power $z^r$. In particular, writing $\delta$ for equality indicators, $N=2n+1$, $u$ for the four auxiliary exponents and $a$ for homogeneous-coordinate exponents, the filter coefficients are
--   $$
--   [z^r v^u X^a]H
--   =\delta_{a,2e_0}\delta_{u,e_T}\delta_{r,0}
--   -\sum_{j=1}^{n+1}\delta_{a,e_0+e_{n+j}}\delta_{u,0}[z^r]\lambda_j
--   +\sum_{j=1}^{N}\delta_{a,2e_j}\delta_{u,je_w}\delta_{r,0}.
--   $$
--   For each perturbed equation the dictionary is the graph or line coefficient selected by the homogenizing exponent, plus the single diagonal perturbation coefficient. Graph rows query only a coefficient of $F_j$; line rows query only coefficients of $c_i$ and $\alpha_i$.
--
--   This dictionary supplies the input coefficient table for Theorem 6.4 when finite-extension scalars are given in a power basis. All coefficients refer to the actual auxiliary forms, and no field or separability hypothesis is needed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, actual graph-line equations (4.1), printed p. 17, homogenization (4.4), printed p. 18, infinity filter (5.2) and resultant (5.3), printed p. 21, input coefficient-access argument in Theorem 6.4, printed pp. 25–26, and power-basis finite-field representation in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.auxiliary_generator_coefficient_dictionary
    {R : Type} [CommRing R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j, b j = a j.succ) (he : ∀ j, e j = b (j.castAdd (n+1)))
      (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        c alpha d i).coeff a).coeff u).coeff r =
        (if a 0 = d i - b.sum (fun _ k => k) then
          Fin.addCases
            (fun j : Fin (n+1) =>
              (if Finsupp.single (j.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if (∀ k : Fin (n+1), b (k.natAdd n) = 0) ∧ u = 0 ∧ r = 0
                then (F j).coeff e else 0))
            (fun j : Fin n =>
              (if Finsupp.single (j.castSucc.natAdd n) 1 = b ∧ u = 0 ∧ r = 0 then 1 else 0) -
              (if Finsupp.single ((Fin.last n).natAdd n) 1 = b ∧ u = 0
                then (c j).coeff r else 0) -
              (if 0 = b ∧ Finsupp.single 2 1 = u then (alpha j).coeff r else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0) +
        (if Finsupp.single i.succ (d i) = a ∧ Finsupp.single 0 1 = u ∧ r = 0
          then 1 else 0)) ∧
    (∀ (a : Fin (n+(n+1)+1) →₀ ℕ) (u : Fin 4 →₀ ℕ) (r : ℕ),
      (((auxiliaryHForm lam).coeff a).coeff u).coeff r =
        (if Finsupp.single 0 2 = a ∧ Finsupp.single 3 1 = u ∧ r = 0 then 1 else 0) -
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1 + Finsupp.single (j.natAdd n).succ 1 = a ∧ u = 0
            then (lam j).coeff r else 0) +
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2 = a ∧ Finsupp.single 1 (j.val+1) = u ∧ r = 0
            then 1 else 0)) := by sorry
