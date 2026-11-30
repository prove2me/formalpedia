-- Prove2me | Theorems.hex_6f.hex_24.Thm_O3_anchorPrefixMethod_anchorSuffix_iff
-- name    : O3.anchorPrefixMethod_anchorSuffix_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:42.282155+00:00
-- url     : https://prove2.me/theorems/6f24b698-35e9-4cd3-9c2b-f0139e8a2604
-- title:
--   O3: anchor Prefix Method anchor Suffix iff
-- statement:
--   Exact bidirectional suffix equivalence.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L258-L272
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L258-L272

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_anchorSuffix_iff (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ)
    {fuel epoch : ℕ} {history pre : OracleTrace d} {result : RunResult d} :
    (anchorPrefixMethod d).runFuel oracle (fuel + 1)
        (.anchoring input f0 g0 G epoch) (pre ++ history) = some result ↔
      ∃ ar : AnchorResult d,
        runAnchor oracle (anchorPrefixConfig input f0 g0 G)
            fuel epoch history = some ar ∧
        result =
          { returned := ar.acceptedPoint
            queries := pre ++ ar.observations } := by sorry
