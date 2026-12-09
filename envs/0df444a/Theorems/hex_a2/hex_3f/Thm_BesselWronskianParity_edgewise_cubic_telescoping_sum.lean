-- Prove2me | Theorems.hex_a2.hex_3f.Thm_BesselWronskianParity_edgewise_cubic_telescoping_sum
-- name    : BesselWronskianParity.edgewise_cubic_telescoping_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:38.944056+00:00
-- url     : https://prove2.me/theorems/a23fbe86-2337-519c-9748-a8ce82f7cc94
-- title:
--   Edgewise cubic telescoping sum: Exact finite telescoping identity for the alternating cubic sum of a_m:
-- statement:
--   Exact finite telescoping identity for the alternating cubic sum of a_m:
--       -sum_{m=1}^{N+1} (-1)^(m+1) m^3 a_m
--         = sum_{m=1}^{N} (-1)^(m+1) m(m+1)(2m+1) w_m w_{m+1}
--           - (-1)^(N+2) (N+1)^3 (N+2) w_{N+1} w_{N+2}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.edgewise_cubic_telescoping_sum` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L101-L150

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.edgewise_cubic_telescoping_sum (w : Nat → Int) (N : Nat) :
    - sumOneTo
        (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
          (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
        (N + 1)
    = sumOneTo
        (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
          * w m * w (m + 1))
        N
      - altSign (N + 1) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int)
        * ((N + 2 : Nat) : Int) * w (N + 1) * w (N + 2) := by sorry
