-- Prove2me | Theorems.hex_61.hex_24.Thm_BesselWronskianParity_edgewise_linear_telescoping_sum
-- name    : BesselWronskianParity.edgewise_linear_telescoping_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:57:33.089719+00:00
-- url     : https://prove2.me/theorems/6124716c-24df-5722-90fb-f88bc715d52f
-- title:
--   Edgewise linear telescoping sum: Exact finite telescoping identity for the linear endpoint sum of
-- statement:
--   Exact finite telescoping identity for the linear endpoint sum of
--       a_m = w_m * ((m-1) w_{m-1} + (m+1) w_{m+1}):
--       sum_{m=1}^{N} (-1)^(m+1) m a_m = (-1)^(N+1) N(N+1) w_N w_{N+1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.edgewise_linear_telescoping_sum` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L75-L92

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.edgewise_linear_telescoping_sum (w : Nat → Int) (N : Nat) :
    sumOneTo
      (fun m => altSign m * (m : Int) *
        (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
      N
    = altSign N * (N : Int) * ((N + 1 : Nat) : Int) * w N * w (N + 1) := by sorry
