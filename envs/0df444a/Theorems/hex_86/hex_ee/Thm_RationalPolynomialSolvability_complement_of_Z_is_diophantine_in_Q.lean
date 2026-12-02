-- Prove2me | Theorems.hex_86.hex_ee.Thm_RationalPolynomialSolvability_complement_of_Z_is_diophantine_in_Q
-- name    : RationalPolynomialSolvability.complement_of_Z_is_diophantine_in_Q
-- status  : Open
-- author  : @LG
-- created : 2026-12-02T01:06:13.662981+00:00
-- url     : https://prove2.me/theorems/86ee6bbe-acf3-5611-b713-f24ce2cc478e
-- title:
--   The nonintegers are Diophantine in $\mathbb{Q}$
-- statement:
--   There is a single polynomial with integer coefficients such that, for every rational number $q$, $q$ is not an integer if and only if the polynomial equation has a rational solution after its variable of index zero is fixed to $q$ and all remaining variables are allowed to range over $\mathbb{Q}$. Equivalently, the subset $\mathbb{Q}\setminus\mathbb{Z}$ is Diophantine in $\mathbb{Q}$.
-- source:
--   Jochen Koenigsmann, “Defining $\mathbb{Z}$ in $\mathbb{Q}$,” Annals of Mathematics 183(1) (2016), Corollary 2: https://doi.org/10.4007/annals.2016.183.1.2

import Mathlib
import Definitions.hex_33.hex_39.Def_RationalPolynomialSolvability

namespace RationalPolynomialSolvability
theorem complement_of_Z_is_diophantine_in_Q :
    DiophantineInQ (fun q : ℚ => ∀ z : ℤ, (z : ℚ) ≠ q) := by
  sorry
end RationalPolynomialSolvability
