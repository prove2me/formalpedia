-- Prove2me | Theorems.hex_49.hex_fc.Thm_PvsNP_NativeMovingFootprint_zero_from_ranked_moving_footprint
-- name    : PvsNP.NativeMovingFootprint.zero_from_ranked_moving_footprint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T05:39:50.334924+00:00
-- url     : https://prove2.me/theorems/49fc4db9-2e30-50a4-99c5-a1fef2897db1
-- title:
--   A ranked moving finite footprint can certify bounded native zero emission
-- statement:
--   Fix a native multitape machine, an explicit input and a deadline $T$. Each work tape has a declared finite alphabet that includes blank and contains every symbol written to that tape. An abstract state retains the control, input- and work-head coordinates, and values in a finite per-tape footprint. At each step, the footprint policy can choose new signed addresses based on the current observation and read tuple.
--
--   Suppose the initial observation satisfies an invariant and has positive rank at most $T$. From every invariant observation, check every allowed read tuple consistent with the known cells, and every choice of allowed values for newly observed cells. Take the exact first matching native action. The update uses a write at the old work head when present, otherwise carries old known values where available. Require that the action emits zero, or that the resulting observation satisfies the invariant and has a strictly smaller positive rank. Then the genuine native run emits zero by $T$.
-- source:
--   Moving-footprint extension of the one-watched-tape rank theorem https://prove2.me/theorems/c3f793b9-5948-5ca4-93f7-d26e3e47fe03 .

import Definitions.hex_82.hex_27.Def_PvsNP_NativeMovingFootprint

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeMovingFootprint

theorem PvsNP.NativeMovingFootprint.zero_from_ranked_moving_footprint (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes)
    (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (start : Footprint d) (policy : Policy d)
    (invariant : Snapshot d → Prop) (rank : Snapshot d → ℕ)
    (initial : invariant (project d (init d) start))
    (budget : rank (project d (init d) start) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ s reads, invariant s → admitted As reads = true → consistent s reads →
      ∀ fresh : Contents (policy s reads), revealedAdmitted As (policy s reads) fresh →
      let act := select x s reads
      let next := update x s act (policy s reads) fresh
      act.output = some 0 ∨ (invariant next ∧ rank next < rank s)) :
    0 ∈ (simulate d x T).1 := by sorry
