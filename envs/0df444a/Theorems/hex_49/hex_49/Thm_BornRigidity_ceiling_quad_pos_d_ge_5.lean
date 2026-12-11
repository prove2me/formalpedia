-- Prove2me | Theorems.hex_49.hex_49.Thm_BornRigidity_ceiling_quad_pos_d_ge_5
-- name    : BornRigidity.ceiling_quad_pos_d_ge_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:31:18.467039+00:00
-- url     : https://prove2.me/theorems/49499a82-95aa-5d17-9d92-23bb8b220493
-- title:
--   Ceiling quad pos d ge 5: Theorem 5: For every d >= 5 (written d = m + 5), the quadratic numerator in
-- statement:
--   Theorem 5: For every d >= 5 (written d = m + 5), the quadratic numerator in
--       d^2/(d+2) - gamma^{ONB}(d) = -2(d^2 - 2d - 6)/((d+1)(d+2))
--       is strictly positive, certifying d^2/(d+2) < gamma^{ONB}(d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.ceiling_quad_pos_d_ge_5` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L244-L265

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.ceiling_quad_pos_d_ge_5 (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d - 2 * d - 6 = (m : Int)^2 + 8 * (m : Int) + 9 ∧
    d * d - 2 * d - 6 > 0 := by sorry
