-- Prove2me | Theorems.hex_8e.hex_d1.Thm_BesselWronskianParity_c3_full_Z_vanishes_zero_neg_one
-- name    : BesselWronskianParity.c3_full_Z_vanishes_zero_neg_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:55:44.610085+00:00
-- url     : https://prove2.me/theorems/8ed1e406-6974-57d8-9c93-808ffbb37713
-- title:
--   C3 full Z vanishes zero neg one: Full-Z symmetry of the cubic summand factor T(m) = (-1)^(m+1) m(m+1)(2m+1):
-- statement:
--   Full-Z symmetry of the cubic summand factor T(m) = (-1)^(m+1) m(m+1)(2m+1):
--       vanishes at m = 0, -1 and satisfies T(-1 - k) = T(k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.c3_full_Z_vanishes_zero_neg_one` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L173-L177

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.c3_full_Z_vanishes_zero_neg_one :
    (0 : Int) * (0 + 1) * (2 * 0 + 1) = 0 ∧ (-1 : Int) * (-1 + 1) * (2 * (-1) + 1) = 0 := by sorry
