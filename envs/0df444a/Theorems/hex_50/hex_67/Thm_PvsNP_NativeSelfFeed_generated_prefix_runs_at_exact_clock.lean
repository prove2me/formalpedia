-- Prove2me | Theorems.hex_50.hex_67.Thm_PvsNP_NativeSelfFeed_generated_prefix_runs_at_exact_clock
-- name    : PvsNP.NativeSelfFeed.generated_prefix_runs_at_exact_clock
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T07:26:30.349376+00:00
-- url     : https://prove2.me/theorems/5067701f-c469-59d6-b390-9ddae6916383
-- title:
--   Generated fixed-prefix prelude preserves native output and halting at every clock
-- statement:
--   Let a native descriptor have no left-moving input action. Suppose the finite collector succeeds on a fixed Boolean prefix, taking one advancing live step per bit. Generate a specialized descriptor by emitting an explicit prelude of fresh rows from the collected actions. For every Boolean suffix and every natural tick bound, its output list and halt flag on the suffix alone agree exactly with the original descriptor on the prefix followed by the suffix. All work tape updates and outputs during the prefix are allowed.
-- source:
--   Native prefix transport, https://prove2.me/theorems/6d4c30f3-b027-5a65-8f4e-fad1197e9a49 .

import Definitions.hex_e4.hex_4f.Def_PvsNP_NativeSelfFeed

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing.MultiTapeTM.Universal PvsNP.NativeSelfFeed

theorem PvsNP.NativeSelfFeed.generated_prefix_runs_at_exact_clock (d : Desc) (front raw : List Bool) (plan : Plan)
    (captured : collect d front d.q₀ (init d).workTapes = some plan)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) (ticks : ℕ) :
    simulate (feed d front) (raw.map Bool.toNat) ticks =
      simulate d ((front ++ raw).map Bool.toNat) ticks := by sorry
