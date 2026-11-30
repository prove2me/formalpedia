-- Prove2me | Theorems.hex_70.hex_d5.Thm_O3_anchorPrefixMethod_admissible_anchor
-- name    : O3.anchorPrefixMethod_admissible_anchor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:53:36.043855+00:00
-- url     : https://prove2.me/theorems/70d58737-1b2d-4cac-a5c3-9f702a340674
-- title:
--   O3: anchor Prefix Method admissible anchor
-- statement:
--   Stage-3 termination transported to the concrete causal prefix.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L369-L428
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L369-L428

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_admissible_anchor
    {p : ℝ} (P : AdmissibleInstance d p)
    (hlarge : P.eps < lpNorm (conjugateExponent p) (P.grad P.x0)) :
    let N := Nat.ceil (Real.logb 2 (P.L / P.M0))
    ∃ ar result,
      runAnchor P.oracle P.anchorConfig (1 + N) 0 [] = some ar ∧
      (anchorPrefixMethod d).run P.oracle P.methodInput ((1 + N) + 2) =
        some result ∧
      result.returned = ar.acceptedPoint ∧
      result.queries = [P.oracle.observe P.x0] ++ ar.observations ∧
      result.callCount = 1 + ar.observations.length ∧
      TraceExact P.oracle result.queries ∧
      result.returnedWasQueried ∧
      ar.acceptedScale < 2 * P.L ∧
      ar.acceptedRadius ≤ 2 * P.radius ∧
      ar.observations.length ≤ 1 + N := by sorry
