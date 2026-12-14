-- Prove2me | Theorems.hex_ba.hex_58.Thm_BoundedPrimeGap_projected_monomial_pairing
-- name    : BoundedPrimeGap.projected_monomial_pairing
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:10:06.76308+00:00
-- url     : https://prove2.me/theorems/ba582568-f5e1-5cc2-9baf-3a07ae27bdad
-- title:
--   Exact monomial integrals and projected marginal pairings on nested simplices
-- statement:
--   In every dimension, the simplex integral of a coordinate monomial times an integer power of the slack has the stated Dirichlet factorial value. For two such monomials on the simplex of radius R and any coordinate i, the integral of the product of their half-line marginals on the remaining simplex of radius r equals two beta factors times an explicit finite binomial sum of Dirichlet moments. The exponents can differ on every coordinate and 0 ≤ r ≤ R.
-- source:
--   D. H. J. Polymath, arXiv:1407.4897v4, Sections 7.1–7.2; Axiom Math, PrimeGapsLib, revision 1faa7b14e82ddebc2772dfb9153922f01b106477, Beta.lean and the explicit epsilon-certificate formulas.

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open MeasureTheory Set BoundedPrimeGap

theorem BoundedPrimeGap.projected_monomial_pairing :
    (∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ (a : ℕ) (e : Fin n → ℕ),
      (∫ t in simplex R n, (R-∑ i,t i)^a * ∏ i, t i^(e i)) =
        R^(n+a+∑ i,e i) * (a.factorial * ∏ i, ((e i).factorial : ℝ)) /
          (n+a+∑ i,e i).factorial) ∧
    ∀ (n : ℕ) (r R : ℝ), 0 ≤ r → r ≤ R →
    ∀ (a b : ℕ) (u v : Fin (n+1) → ℕ) (i : Fin (n+1)),
      let mono := fun (d : ℕ) (e : Fin (n+1) → ℕ) =>
        (simplex R (n+1)).indicator (fun t => (R-∑ j,t j)^d * ∏ j, t j^(e j))
      let line := fun (d : ℕ) (e : Fin (n+1) → ℕ) (y : Fin n → ℝ) =>
        ∫ s in Ici (0:ℝ), mono d e (i.insertNth (α := fun _ => ℝ) s y)
      let B := fun (d h : ℕ) => (d.factorial * h.factorial : ℝ) / (d+h+1).factorial
      let D := (a+u i+1)+(b+v i+1)
      let e := fun j : Fin n => u (i.succAbove j) + v (i.succAbove j)
      (∫ y in simplex r n, line a u y * line b v y) =
        (B a (u i) * B b (v i)) *
          ∑ j ∈ Finset.range (D+1), (D.choose j : ℝ) * (R-r)^(D-j) *
            (r^(n+j+∑ z,e z) * (j.factorial * ∏ z, ((e z).factorial : ℝ)) /
              (n+j+∑ z,e z).factorial) := by
  sorry
