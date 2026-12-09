-- Prove2me | Theorems.hex_c2.hex_38.Thm_BesselWronskianParity_small_beta_anchor_coeff
-- name    : BesselWronskianParity.small_beta_anchor_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:55:07.479586+00:00
-- url     : https://prove2.me/theorems/c238c29c-214f-5bec-9a49-92ec0423af09
-- title:
--   Small beta anchor coeff: Exact cleared-denominator anchor coefficient:
-- statement:
--   Exact cleared-denominator anchor coefficient:
--       a_2 = beta^6/256, b_1 = beta^4/16 => -a_2 b_1 * 4 = -beta^10/1024,
--       and normalizing by -4096/beta^10 yields the limit coefficient 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.small_beta_anchor_coeff` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L42-L47

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.small_beta_anchor_coeff :
    (-4096 : Int) * (-4) = 4 * (256 * 16) := by sorry
