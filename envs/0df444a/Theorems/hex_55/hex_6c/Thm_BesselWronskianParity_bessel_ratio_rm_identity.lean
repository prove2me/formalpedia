-- Prove2me | Theorems.hex_55.hex_6c.Thm_BesselWronskianParity_bessel_ratio_rm_identity
-- name    : BesselWronskianParity.bessel_ratio_rm_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:08.499984+00:00
-- url     : https://prove2.me/theorems/556cdefa-3066-5d2b-8fb1-91b558342f09
-- title:
--   Bessel ratio rm identity: Exact cleared-denominator identity for r_m = ((m-1)/m)(2m/beta + R)^2 + ((m+1)/m) R^2
-- statement:
--   Exact cleared-denominator identity for r_m = ((m-1)/m)(2m/beta + R)^2 + ((m+1)/m) R^2
--       = 2 R^2 + 4(m-1)R/beta + 4m(m-1)/beta^2 (valid for all m >= 1, beta > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.bessel_ratio_rm_identity` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L196-L201

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.bessel_ratio_rm_identity (m beta R : Int) :
    (m - 1) * (2 * m + beta * R) * (2 * m + beta * R) + (m + 1) * (beta * R) * (beta * R)
    = m * (2 * (beta * R) * (beta * R) + 4 * (m - 1) * (beta * R) + 4 * m * (m - 1)) := by sorry
