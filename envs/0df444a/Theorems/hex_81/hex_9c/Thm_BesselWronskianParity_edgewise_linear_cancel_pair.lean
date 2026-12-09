-- Prove2me | Theorems.hex_81.hex_9c.Thm_BesselWronskianParity_edgewise_linear_cancel_pair
-- name    : BesselWronskianParity.edgewise_linear_cancel_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:27.144507+00:00
-- url     : https://prove2.me/theorems/819c73c4-8858-5600-91ad-a83d7842e00a
-- title:
--   Edgewise linear cancel pair: Pair-level cancellation of the linear endpoint coefficient attached to w_m w_{m+1}
-- statement:
--   Pair-level cancellation of the linear endpoint coefficient attached to w_m w_{m+1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.edgewise_linear_cancel_pair` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L68-L73

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.edgewise_linear_cancel_pair (m : Nat) :
    altSign m * (m : Int) * ((m + 1 : Nat) : Int)
    + altSign (m + 1) * ((m + 1 : Nat) : Int) * (m : Int) = 0 := by sorry
