-- Prove2me | Theorems.hex_4a.hex_47.Thm_BesselWronskianParity_perturbation_gap23_preserved
-- name    : BesselWronskianParity.perturbation_gap23_preserved
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:02.554168+00:00
-- url     : https://prove2.me/theorems/4a47f65a-61a6-5855-bdf2-694b88183860
-- title:
--   Perturbation gap23 preserved: Gap 2-3 preservation (cleared by B2 > 0):
-- statement:
--   Gap 2-3 preservation (cleared by B2 > 0):
--       If 2 * h < B2 * D23 (i.e. h < B2 * D23 / 2),
--       then D23 * B2 - h > (1/2) * D23 * B2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.perturbation_gap23_preserved` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L309-L316

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.perturbation_gap23_preserved
    (B2 D23 h : Int)
    (hh_hi : 2 * h < B2 * D23) :
    B2 * D23 < 2 * (B2 * D23 - h) := by sorry
