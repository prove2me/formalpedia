-- Prove2me | Theorems.hex_b8.hex_54.Thm_BesselWronskianParity_edgewise_cubic_pair_coeff
-- name    : BesselWronskianParity.edgewise_cubic_pair_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:55:24.254233+00:00
-- url     : https://prove2.me/theorems/b854743f-db63-5a80-acf3-be3e863abff1
-- title:
--   Edgewise cubic pair coeff: Pair-level algebraic identity for the cubic coefficient attached to w_m w_{m+1}:
-- statement:
--   Pair-level algebraic identity for the cubic coefficient attached to w_m w_{m+1}:
--       (m+1)^3 m - m^3 (m+1) = m (m+1) (2m+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.edgewise_cubic_pair_coeff` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L94-L99

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.edgewise_cubic_pair_coeff (m : Int) :
    (m + 1) * (m + 1) * (m + 1) * m - m * m * m * (m + 1)
    = m * (m + 1) * (2 * m + 1) := by sorry
