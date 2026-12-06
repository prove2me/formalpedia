-- Prove2me | Theorems.hex_6d.hex_4c.Thm_PvsNP_NativePrefixTransport_one_way_prefix_split_exact
-- name    : PvsNP.NativePrefixTransport.one_way_prefix_split_exact
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T07:15:31.442171+00:00
-- url     : https://prove2.me/theorems/6d4c30f3-b027-5a65-8f4e-fad1197e9a49
-- title:
--   Exact prefix checkpoint and suffix replay for a native one-way input head
-- statement:
--   Consider a native multitape descriptor whose input-head action never moves left. Run it on a finite prefix alone until its input head first reaches the cell immediately to the right of that prefix. Serialize the complete configuration and the output so far at that tick. For any suffix, reset only the cached input-head coordinate to one and continue on the suffix as a new raw input. At each elapsed time the result is identical to continuing the original machine on the prefix concatenated with the suffix, after adding the prefix length to the input-head coordinate. This includes the full work tapes, control, accumulated output and all ticks including after halting.
-- source:
--   Native one-way simulation for the P vs NP mission, https://prove2.me/theorems/c63cac9f-1f09-57f2-913d-ca6c3af374be .

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.NativePrefixTransport.one_way_prefix_split_exact (d : Desc) (front raw : List ℕ) (ticks : ℕ)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg)
    (inside : ∀ t < ticks,
      ((stepOut d front)^[t] (init d, [])).1.inputPos ≤ front.length)
    (arrives : ((stepOut d front)^[ticks] (init d, [])).1.inputPos = front.length+1) :
    let cached := (stepOut d front)^[ticks] (init d, [])
    let reset : SCfg × List ℕ := ({cached.1 with inputPos := 1}, cached.2)
    ∀ extra : ℕ,
      let post := (stepOut d raw)^[extra] reset
      (stepOut d (front ++ raw))^[extra+ticks] (init d, []) =
        ({post.1 with inputPos := front.length+post.1.inputPos}, post.2) := by sorry
