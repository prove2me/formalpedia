-- Prove2me | Theorems.hex_58.hex_1e.Thm_LinearSAT_linear_of_account
-- name    : LinearSAT.linear_of_account
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:25:21.121284+00:00
-- url     : https://prove2.me/theorems/581e9efd-e783-5572-a2b7-0f6170183dc1
-- title:
--   A decreasing instruction budget implies linear time
-- statement:
--   Let $M$ be any legal deterministic machine and $L$ any language of bit strings. Suppose every input $x$ has a state invariant and a natural budget, with a uniform $C>0$ bounding initial budgets by $C(|x|+1)$. Initially the invariant holds. In each invariant state the budget is positive and the instruction either halts with the correct verdict or preserves the invariant while strictly decreasing the budget. A draw is impossible. Then
--
--   $$
--   \mathrm{LinearAccount}(M,L)\ \Longrightarrow\ L\in\mathrm{DTIME}(n).
--   $$
--
--   This criterion turns local statements about the actual transition function into a global worst-case time guarantee. It does not assume that an account for SAT exists.
-- source:
--   Research target 5 and the mission's instruction accounting interface. Václav Rozhoň, TCS500 Atlas, edition 59bcdc22, Group A, RAM.lean, AtlasA.RAM.BF, BF.enc, BF.val, restricted, step, packed and run. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean

import Definitions.hex_5a.hex_f2.Def_LinearSAT_Credits

open AtlasA LinearSAT

theorem LinearSAT.linear_of_account (M : Machine) (L : Lang) (a : LinearAccount M L) :
    L ∈ DTIME (fun n => n) := by sorry
