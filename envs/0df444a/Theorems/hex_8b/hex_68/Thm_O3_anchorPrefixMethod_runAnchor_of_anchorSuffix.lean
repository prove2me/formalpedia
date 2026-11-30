-- Prove2me | Theorems.hex_8b.hex_68.Thm_O3_anchorPrefixMethod_runAnchor_of_anchorSuffix
-- name    : O3.anchorPrefixMethod_runAnchor_of_anchorSuffix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:31:46.651313+00:00
-- url     : https://prove2.me/theorems/8b682193-a7eb-466c-8302-2a40830bf761
-- title:
--   O3: anchor Prefix Method run Anchor of anchor Suffix
-- statement:
--   Every causal suffix success reconstructs the identical proof-level anchor
--   result.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L201-L255
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L201-L255

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_runAnchor_of_anchorSuffix (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ) :
    ∀ {fuel epoch : ℕ} {history pre : OracleTrace d} {result : RunResult d},
      (anchorPrefixMethod d).runFuel oracle (fuel + 1)
          (.anchoring input f0 g0 G epoch) (pre ++ history) = some result →
      ∃ ar : AnchorResult d,
        runAnchor oracle (anchorPrefixConfig input f0 g0 G)
            fuel epoch history = some ar ∧
        result =
          { returned := ar.acceptedPoint
            queries := pre ++ ar.observations } := by sorry
