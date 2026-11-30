-- Prove2me | Theorems.hex_9a.hex_3f.Thm_O3_Stage3Anchor_p_mul_conjugateExponent_sub_one
-- name    : O3.Stage3Anchor.p_mul_conjugateExponent_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:39:24.217014+00:00
-- url     : https://prove2.me/theorems/9a3f1f6e-5a8f-422b-85ce-55c431d87909
-- title:
--   Stage3 Anchor: p mul conjugate Exponent sub one
-- statement:
--   The Stage3 Anchor construction uses the p mul conjugate Exponent sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L23-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L23-L26

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.p_mul_conjugateExponent_sub_one {p : ℝ} (hp : 1 < p) :
    p * (conjugateExponent p - 1) = conjugateExponent p := by sorry
