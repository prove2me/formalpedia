-- Prove2me | Theorems.hex_90.hex_c6.Thm_BesselWronskianParity_sign_flip_choice_exact
-- name    : BesselWronskianParity.sign_flip_choice_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:14.76072+00:00
-- url     : https://prove2.me/theorems/90c66e58-7a48-56a8-b8f4-79ac388d9930
-- title:
--   Sign flip choice exact: Sign-flip amplitude bounds at beta = R:
-- statement:
--   Sign-flip amplitude bounds at beta = R:
--       If |c3| < rho/4 and 0 < eps < rho/4 (cleared by 4), then h_+ = -c3 + eps and h_- = -c3 - eps
--       satisfy |h_±| < rho/2 < rho, c3 + h_+ = eps > 0, and c3 + h_- = -eps < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.sign_flip_choice_exact` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L364-L378

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.sign_flip_choice_exact
    (c3 eps rho : Int)
    (hc3_lo : -rho < 4 * c3) (hc3_hi : 4 * c3 < rho)
    (heps_pos : 0 < eps) (heps_hi : 4 * eps < rho) :
    let hp := -c3 + eps
    let hm := -c3 - eps
    (-rho < 2 * hp ∧ 2 * hp < rho)
    ∧ (-rho < 2 * hm ∧ 2 * hm < rho)
    ∧ (c3 + hp = eps ∧ 0 < c3 + hp)
    ∧ (c3 + hm = -eps ∧ c3 + hm < 0) := by sorry
