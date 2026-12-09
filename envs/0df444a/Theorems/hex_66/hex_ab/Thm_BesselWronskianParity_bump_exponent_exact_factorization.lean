-- Prove2me | Theorems.hex_66.hex_ab.Thm_BesselWronskianParity_bump_exponent_exact_factorization
-- name    : BesselWronskianParity.bump_exponent_exact_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:09.009118+00:00
-- url     : https://prove2.me/theorems/66ab1b5c-844d-535e-b677-2bbe18d3eb7f
-- title:
--   Bump exponent exact factorization: Exact algebraic factorization of the flat-at-0 bump exponent:
-- statement:
--   Exact algebraic factorization of the flat-at-0 bump exponent:
--       -1/beta^2 + 1/R^2 - 2(beta - R)/R^3 = -(beta - R)^2 (2 beta + R) / (beta^2 R^3).
--       Proved purely algebraically without calculus.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.bump_exponent_exact_factorization` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L318-L324

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.bump_exponent_exact_factorization (beta R : Int) :
    - (R * R * R) + beta * beta * R - 2 * beta * beta * (beta - R)
    = - ((beta - R) * (beta - R) * (2 * beta + R)) := by sorry
