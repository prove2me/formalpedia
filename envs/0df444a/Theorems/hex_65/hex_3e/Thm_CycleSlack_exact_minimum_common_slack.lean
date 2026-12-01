-- Prove2me | Theorems.hex_65.hex_3e.Thm_CycleSlack_exact_minimum_common_slack
-- name    : CycleSlack.exact_minimum_common_slack
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:08:08.130831+00:00
-- url     : https://prove2.me/theorems/653e1700-acec-5c6c-b93a-5c0b64f3671a
-- title:
--   The exact minimum common slack for finite difference constraints
-- statement:
--   Let a finite directed multigraph have a real threshold on each edge and designate each edge either hard or relaxable. For a nonnegative common slack s, the difference constraints require potential(target(e)) ≥ potential(source(e)) + threshold(e) − s for relaxable edges and impose no slack on hard edges. A simple directed cycle has total original weight w and k relaxable edges, counting its edges. If a hard-only simple cycle has positive weight, no nonnegative slack is feasible. Otherwise, the least feasible nonnegative slack is max(0, max_C w(C)/k(C)), where C ranges over simple directed cycles with k(C)>0 and the inner maximum is taken to be 0 when there are no such cycles. The formal statement characterizes this maximum by its nonnegative upper bounds and asserts feasibility at that least value. This is an abstract finite difference-constraints result, not a claim about a specific cryptographic system.
-- source:
--   S02 candidate event S02:318; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_44.hex_44.Def_T69S02CycleSlack

theorem CycleSlack.exact_minimum_common_slack {n m : ℕ} (g : CycleSlack.Graph n m) : ((∃ c : CycleSlack.SimpleCycle g, CycleSlack.relaxedCount c = 0 ∧ 0 < CycleSlack.cycleWeight c) → ∀ slack : ℝ, 0 ≤ slack → ¬ CycleSlack.Feasible g slack) ∧ ((∀ c : CycleSlack.SimpleCycle g, CycleSlack.relaxedCount c = 0 → CycleSlack.cycleWeight c ≤ 0) → ∃ minimum : ℝ, 0 ≤ minimum ∧ CycleSlack.Feasible g minimum ∧ (∀ slack : ℝ, 0 ≤ slack → (CycleSlack.Feasible g slack ↔ minimum ≤ slack)) ∧ (∀ upper : ℝ, 0 ≤ upper → (minimum ≤ upper ↔ ∀ c : CycleSlack.SimpleCycle g, 0 < CycleSlack.relaxedCount c → CycleSlack.cycleWeight c ≤ upper * (CycleSlack.relaxedCount c : ℝ)))) := by sorry
