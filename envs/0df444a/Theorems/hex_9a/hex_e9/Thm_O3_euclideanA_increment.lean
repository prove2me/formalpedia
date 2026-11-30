-- Prove2me | Theorems.hex_9a.hex_e9.Thm_O3_euclideanA_increment
-- name    : O3.euclideanA_increment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:38:59.606654+00:00
-- url     : https://prove2.me/theorems/9ae91986-62e0-56bc-b3f5-4392ce1e4cbf
-- title:
--   O3: euclidean A increment
-- statement:
--   Exact defining increment of the cumulative weight.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L38-L41
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L38-L41

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
set_option autoImplicit true
open O3

theorem O3.euclideanA_increment (k : ℕ) :
    euclideanA (k + 1) - euclideanA k = euclideanWeight (euclideanA k) := by sorry
