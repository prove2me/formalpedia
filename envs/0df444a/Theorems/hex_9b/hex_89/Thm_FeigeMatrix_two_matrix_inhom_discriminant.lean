-- Prove2me | Theorems.hex_9b.hex_89.Thm_FeigeMatrix_two_matrix_inhom_discriminant
-- name    : FeigeMatrix.two_matrix_inhom_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:22:17.886599+00:00
-- url     : https://prove2.me/theorems/9b898f3e-675e-5d50-bcb3-5d5bd7b82749
-- title:
--   Two matrix inhom discriminant: Exact characteristic polynomial factorization for the inhomogeneous two-matrix
-- statement:
--   Exact characteristic polynomial factorization for the inhomogeneous two-matrix
--       noncommutative threshold `lambda_crit^{mat}(2, d; mu1, mu2)`:
--       `4 * (L - d*mu1) * (L - d*mu2) - 4*d*mu1*mu2
--         = (2*L - d*(mu1 + mu2))^2 - (d^2*(mu1 - mu2)^2 + 4*d*mu1*mu2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FeigeMatrix.two_matrix_inhom_discriminant` from `src/lean/FeigeMatrix.lean` (`ARR-2026-7RAHGSBBKX9B98XN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Noncommutative and Multidimensional Feige-Samuels Small-Deviation Theory: Exact Collapse Thresholds, Unbounded Quantum-Classical Separation, and Matrix Small-Ba", AIRR.SCIENCE record ARR-2026-7RAHGSBBKX9B98XN, https://airr.science/papers/ARR-2026-7RAHGSBBKX9B98XN/ — src/lean/FeigeMatrix.lean#L102-L154

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem FeigeMatrix.two_matrix_inhom_discriminant (d mu1 mu2 L : Int) :
    4 * ((L - d * mu1) * (L - d * mu2) - d * mu1 * mu2) =
      (2 * L - d * (mu1 + mu2)) * (2 * L - d * (mu1 + mu2)) -
        (d * d * ((mu1 - mu2) * (mu1 - mu2)) + 4 * d * mu1 * mu2) := by sorry
