-- Prove2me | Theorems.hex_7e.hex_50.Thm_BesselWronskianParity_global_ratio_gap_strict_lower_bound
-- name    : BesselWronskianParity.global_ratio_gap_strict_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:20.516358+00:00
-- url     : https://prove2.me/theorems/7e5001d8-80ea-5a11-98ff-1b02f07c41df
-- title:
--   Global ratio gap strict lower bound: Exact cleared-denominator strict lower bound (global strict ratio ordering core):
-- statement:
--   Exact cleared-denominator strict lower bound (global strict ratio ordering core):
--       For any integer m >= 1 and positive rationals beta = bn/bd, R = rn/rd (with bn,bd,rn,rd > 0)
--       satisfying the Riccati/Amos bound 1/R - R > (2m+1)/beta (i.e. bn*(rd^2 - rn^2) > (2m+1)*bd*rn*rd),
--       the excess term d_num * (beta*(1+R^2) - 3*R) is strictly positive,
--       certifying r_{m+1} - r_m > 2(2m+1)/beta^2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.global_ratio_gap_strict_lower_bound` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L216-L243

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.global_ratio_gap_strict_lower_bound
    (m bn bd rn rd : Int)
    (hm : 1 ≤ m) (hbn : 0 < bn) (hbd : 0 < bd) (hrn : 0 < rn) (hrd : 0 < rd)
    (hamos : (2 * m + 1) * bd * rn * rd < bn * (rd * rd - rn * rn)) :
    let d_num := bn * (rd * rd - rn * rn) - (2 * m + 1) * bd * rn * rd
    let factor := bn * (rd * rd + rn * rn) - 3 * bd * rn * rd
    0 < d_num ∧ 0 < factor ∧ 0 < d_num * factor := by sorry
