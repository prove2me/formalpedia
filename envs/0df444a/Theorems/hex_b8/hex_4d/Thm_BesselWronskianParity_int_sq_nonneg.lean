-- Prove2me | Theorems.hex_b8.hex_4d.Thm_BesselWronskianParity_int_sq_nonneg
-- name    : BesselWronskianParity.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:54:27.480537+00:00
-- url     : https://prove2.me/theorems/b84d5ff2-2a62-55fd-acf8-363e12fe0155
-- title:
--   Int sq nonneg (ARR-2026-3FHSR0Q6W49X38F6)
-- statement:
--   Formalized theorem `BesselWronskianParity.int_sq_nonneg` from **Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity** (`ARR-2026-3FHSR0Q6W49X38F6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L15-L21

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
