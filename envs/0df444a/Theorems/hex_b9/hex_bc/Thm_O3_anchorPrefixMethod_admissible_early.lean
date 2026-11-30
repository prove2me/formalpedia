-- Prove2me | Theorems.hex_b9.hex_bc.Thm_O3_anchorPrefixMethod_admissible_early
-- name    : O3.anchorPrefixMethod_admissible_early
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:53:02.141812+00:00
-- url     : https://prove2.me/theorems/b9bce05d-3713-5aa9-8fc8-4d85321869bc
-- title:
--   O3: anchor Prefix Method admissible early
-- statement:
--   The public one-query early branch specialized to any admissible instance;
--   the method itself remains the same dimension-indexed object.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L111-L122
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L111-L122

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_admissible_early {p : ℝ}
    (P : AdmissibleInstance d p)
    (hsmall : lpNorm (conjugateExponent p) (P.grad P.x0) ≤ P.eps) :
    ∃ result,
      (anchorPrefixMethod d).run P.oracle P.methodInput 2 = some result ∧
      result.returned = P.x0 ∧
      result.queries = [P.oracle.observe P.x0] ∧
      result.callCount = 1 ∧
      TraceExact P.oracle result.queries ∧
      result.returnedWasQueried := by sorry
