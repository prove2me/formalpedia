-- Prove2me | Theorems.hex_af.hex_da.Thm_O3_Stage9Certificate_ogmg_endpoint_audit_n3
-- name    : O3.Stage9Certificate.ogmg_endpoint_audit_n3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:46:30.079535+00:00
-- url     : https://prove2.me/theorems/afdaaa68-1bb2-5999-be8d-5b8b5f1a60b0
-- title:
--   Stage9 Certificate: ogmg endpoint audit n3
-- statement:
--   Exact source endpoint and both ordinary-coefficient audits at `n=3`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L264-L275
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L264-L275

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.ogmg_endpoint_audit_n3 (g : ℕ → ℝ) :
    stage9Theta 3 3 = 1 ∧
      stage9Theta 3 0 ^ 2 - stage9Theta 3 0 =
        2 * stage9Theta 3 1 ^ 2 ∧
      stage9Theta 3 1 ^ 2 - stage9Theta 3 1 = stage9Theta 3 2 ^ 2 ∧
      stage9Theta 3 2 ^ 2 - stage9Theta 3 2 = stage9Theta 3 3 ^ 2 ∧
      auditP 3 g 4 = g 3 := by sorry
