-- Prove2me | Theorems.hex_9b.hex_d4.Thm_WeilConjectures_Etale_mem_map_C_of_map_residueField_eq_zero
-- name    : WeilConjectures.Etale.mem_map_C_of_map_residueField_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:56.40501+00:00
-- url     : https://prove2.me/theorems/9bd4d0d8-ce3a-5926-9b4d-3422ca8dc1ed
-- title:
--   Polynomials vanishing in $\kappa(\mathfrak p)[X]$ lie in $\mathfrak pR[X]$
-- statement:
--   If $f\in R[X]$ maps to $0$ in $\kappa(\mathfrak p)[X]$, then $f\in\mathfrak pR[X]$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
variable {R : Type} [CommRing R]

theorem WeilConjectures.Etale.mem_map_C_of_map_residueField_eq_zero (p : Ideal R) [p.IsPrime] {f : R[X]}
    (hf : f.map (algebraMap R p.ResidueField) = 0) : f ∈ p.map C := by sorry
