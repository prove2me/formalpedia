-- Prove2me | Theorems.hex_aa.hex_a5.Thm_O3_Stage9Certificate_ogmg_certificate_audit_n1
-- name    : O3.Stage9Certificate.ogmg_certificate_audit_n1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:45:55.321771+00:00
-- url     : https://prove2.me/theorems/aaa5bec3-cb09-4fdc-9127-8fc37d0d3036
-- title:
--   Stage9 Certificate: ogmg certificate audit n1
-- statement:
--   Independent exact audit at the smallest legal horizon.  This unfolds the
--   literal source recurrence with `v_{-1}=U`, the terminal `v_1`, and the special
--   theta equation; no convergence theorem is used.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L184-L226
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L184-L226

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.ogmg_certificate_audit_n1
    (M U fstar f0 f1 g0 g1 : ℝ) (hM : M ≠ 0) :
    let theta := stage9Theta 1
    let kappa := stage9Kappa 1
    let v0 := U - g0 / M
    let u1 := scalarOgmgNext (theta 0) (theta 1) U v0 U
    let v1 := u1 - g1 / M
    let fval := auditTwo f0 f1
    let grad := auditTwo g0 g1
    let vel := auditTwo v0 v1
    let gradSq := fun i => (grad i) ^ 2
    let pairTerm := fun i j => grad j * (vel i - vel j)
    f0 - fstar - (theta 0) ^ 2 / (2 * M) * g1 ^ 2 =
      ogmgCertificateRhs 1 kappa (ogmgPsi M fstar fval gradSq) pairTerm := by sorry
