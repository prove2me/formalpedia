-- Prove2me | Theorems.hex_b6.hex_40.Thm_V7_Stage1E03_horizon_gradient_budget
-- name    : V7.Stage1E03.horizon_gradient_budget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:19:45.273834+00:00
-- url     : https://prove2.me/theorems/b640db0b-a945-46b8-9ee3-a551268a1db4
-- title:
--   Stage1 E03: horizon gradient budget
-- statement:
--   The Stage1 E03 construction uses the horizon gradient budget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L139-L171
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L139-L171

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable

theorem V7.Stage1E03.horizon_gradient_budget {eps M D : ℝ}
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (hkappa : 1 ≤ M * D / eps) :
    let n := horizon eps M D
    2 * Real.sqrt 2 * M * D /
        (((n : ℝ) + 1) * ((n : ℝ) + 1)) ≤ eps := by sorry
