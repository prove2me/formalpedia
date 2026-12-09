-- Prove2me | Theorems.hex_57.hex_b0.Thm_BesselWronskianParity_perturbation_positivity_preserved
-- name    : BesselWronskianParity.perturbation_positivity_preserved
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:50.547198+00:00
-- url     : https://prove2.me/theorems/57b09b5c-bf34-5215-b86b-0604ccd8af24
-- title:
--   Perturbation positivity preserved: Positivity preservation: if -rho < h and rho <= min(A1/4, A2/2),
-- statement:
--   Positivity preservation: if -rho < h and rho <= min(A1/4, A2/2),
--       then A1 + 2h > A1/2 and A2 + h > A2/2 (cleared by factor 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.perturbation_positivity_preserved` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L281-L288

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.perturbation_positivity_preserved
    (A1 A2 h rho : Int)
    (hrho1 : 4 * rho ≤ A1) (hrho2 : 2 * rho ≤ A2)
    (hh_lo : -rho < h) :
    A1 < 2 * (A1 + 2 * h) ∧ A2 < 2 * (A2 + h) := by sorry
