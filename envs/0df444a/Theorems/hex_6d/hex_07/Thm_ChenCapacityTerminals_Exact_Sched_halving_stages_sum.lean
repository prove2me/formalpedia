-- Prove2me | Theorems.hex_6d.hex_07.Thm_ChenCapacityTerminals_Exact_Sched_halving_stages_sum
-- name    : ChenCapacityTerminals.Exact.Sched.halving_stages_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:03.176544+00:00
-- url     : https://prove2.me/theorems/6d07dabc-12d8-47de-b16a-725010f1dd3c
-- title:
--   Theorem 1.1 schedule: halving from $d_0$ takes $\lfloor\log_2 d_0\rfloor$ stages and $\sum_i d_i\le 2d_0$
-- statement:
--   This is the halving bookkeeping in the schedule and the proof of Theorem 1.1.
--
--   Start at $d_0\ge1$ (the paper takes $d_0=\lceil\sqrt n\rceil$) and repeatedly replace $d$ by $\lfloor d/2\rfloor$ (the schedule's $g=\max\{1,\lfloor d/2\rfloor\}$ while $d\ge2$). Then:
--
--   1. after $i$ halvings the value is $d_i=\lfloor d_0/2^i\rfloor$;
--   2. $d_i\ge1$ for every $i\le\lfloor\log_2 d_0\rfloor$, and $d_{\lfloor\log_2 d_0\rfloor}=1$, so the schedule reaches the final all-remaining-vertices batch after $\lfloor\log_2 d_0\rfloor$ halvings and the cap $\max\{1,\cdot\}$ is never active before that;
--   3. for every $k$,
--   $$\sum_{i<k}d_i\le 2d_0 .$$
--
--   In the paper: "Since $d$ is halved, $\sum_i d_i=O(d_0)$". This bounds the total terminal-construction cost $\widetilde O(M\sum_i d_i)$ by $\widetilde O(Md_0)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, 'The schedule' (step 2: g = max{1, ⌊d/2⌋}, 'replace d by g') and proof of Theorem 1.1: 'All terminal constructions also fit within Õ(M Σ_i d_i). Since d is halved, Σ_i d_i = O(d0)'.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem halving_stages_sum (d₀ : ℕ) (hd : 1 ≤ d₀) :
    -- the halving schedule d ↦ ⌊d/2⌋ started at d₀ gives d₀ / 2^i at stage i
    (∀ i : ℕ, (fun d : ℕ => d / 2)^[i] d₀ = d₀ / 2 ^ i) ∧
    -- every stage up to ⌊log₂ d₀⌋ has d ≥ 1, and that stage has d = 1
    (∀ i ≤ Nat.log 2 d₀, 1 ≤ d₀ / 2 ^ i) ∧ d₀ / 2 ^ Nat.log 2 d₀ = 1 ∧
    -- the stage sizes sum to at most 2 d₀
    (∀ k : ℕ, ((Finset.range k).sum fun i => (d₀ / 2 ^ i : ℕ)) ≤ 2 * d₀) := by sorry

end ChenCapacityTerminals.Exact.Sched
