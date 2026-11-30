-- Prove2me | Theorems.hex_b5.hex_da.Thm_V7_Stage6StrictDeterministic_hard_affine_observation_eq
-- name    : V7.Stage6StrictDeterministic.hard_affine_observation_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:44:54.591951+00:00
-- url     : https://prove2.me/theorems/b5daf670-e853-414c-95d4-eb153efbea6a
-- title:
--   Stage6 Strict Deterministic: hard affine observation eq
-- statement:
--   On the whole pre-transition half-line, both exact oracle fields coincide.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L6-L14
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L6-L14

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hard_affine_observation_eq {eps H : ℝ} (x0 : StrictPoint)
    (x : StrictPoint) (hx : x 0 - x0 0 < H) :
    (hardOracle eps x0 H).observe x = (strictAffineOracle eps x0).observe x := by sorry
