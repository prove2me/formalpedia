-- Prove2me | Theorems.hex_ba.hex_5e.Thm_O3_anchorPrefixMethod_early_run
-- name    : O3.anchorPrefixMethod_early_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:48.823122+00:00
-- url     : https://prove2.me/theorems/ba5e8623-c038-47eb-9c87-29ad4e5f1dcc
-- title:
--   O3: anchor Prefix Method early run
-- statement:
--   The one-query early-success execution, before any anchor probe.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L77-L86
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L77-L86

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_early_run (oracle : PairOracle d)
    (input : MethodInput d)
    (hsmall : lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0) ≤ input.eps) :
    (anchorPrefixMethod d).run oracle input 2 =
      some
        { returned := input.x0
          queries := [oracle.observe input.x0] } := by sorry
