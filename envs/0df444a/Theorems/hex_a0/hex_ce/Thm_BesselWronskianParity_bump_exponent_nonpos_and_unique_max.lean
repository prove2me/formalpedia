-- Prove2me | Theorems.hex_a0.hex_ce.Thm_BesselWronskianParity_bump_exponent_nonpos_and_unique_max
-- name    : BesselWronskianParity.bump_exponent_nonpos_and_unique_max
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:45.456857+00:00
-- url     : https://prove2.me/theorems/a0cee81c-424d-5104-a304-7dade0426800
-- title:
--   Bump exponent nonpos and unique max: Global nonpositivity and unique maximum at beta = R of the bump exponent:
-- statement:
--   Global nonpositivity and unique maximum at beta = R of the bump exponent:
--       For all beta > 0 and R > 0, -(beta - R)^2 (2 beta + R) <= 0, with equality iff beta = R.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.bump_exponent_nonpos_and_unique_max` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L326-L345

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.bump_exponent_nonpos_and_unique_max
    (beta R : Int) (hb : 0 < beta) (hR : 0 < R) :
    - ((beta - R) * (beta - R) * (2 * beta + R)) ≤ 0
    ∧ (- ((beta - R) * (beta - R) * (2 * beta + R)) = 0 ↔ beta = R) := by sorry
