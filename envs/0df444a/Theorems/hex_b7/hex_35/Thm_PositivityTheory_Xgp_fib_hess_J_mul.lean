-- Prove2me | Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
-- name    : PositivityTheory.Xgp.fib_hess.J.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:23:25.102415+00:00
-- url     : https://prove2.me/theorems/b7353c72-8951-4d3c-9579-ba609d1ebbef
-- title:
--   J: mul
-- statement:
--   The J construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L53-L68

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem PositivityTheory.Xgp.fib_hess.J.mul {f g : E → ℝ} {z : E} {v v' : ℝ} {L L' : E → ℝ} {B B' : E → E → ℝ}
    (hf : J f z v L B) (hg : J g z v' L' B') :
    J (fun y => f y * g y) z (v * v') (fun u => v * L' u + v' * L u)
      (fun u w => v * B' u w + v' * B u w + L u * L' w + L w * L' u) := by sorry
