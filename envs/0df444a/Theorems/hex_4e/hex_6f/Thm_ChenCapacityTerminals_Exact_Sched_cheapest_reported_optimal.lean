-- Prove2me | Theorems.hex_4e.hex_6f.Thm_ChenCapacityTerminals_Exact_Sched_cheapest_reported_optimal
-- name    : ChenCapacityTerminals.Exact.Sched.cheapest_reported_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:20.46473+00:00
-- url     : https://prove2.me/theorems/4e6f5906-6e5f-4def-9fdf-9320f6a9d6a4
-- title:
--   Corollary 4.2: with all nonroots as terminals, the cheapest reported cut below $U$ is optimal
-- statement:
--   This is the certification step in the proof of Corollary 4.2, where Theorem 3.2 is run with all nonroot vertices as terminals.
--
--   Let $f$ be the rooted cut function and $T$ the terminal set, containing every nonroot vertex. For $t\in T$, let $\mathrm{val}(t)$ be its pair value: $\mathrm{val}(t)\le f(X)$ for every $X\ni t$ avoiding $r$, with equality for some such $X$. Suppose the batch reports at least one terminal with $\mathrm{val}(t)<U$. Recall that Theorem 3.2 returns exact values below $U$ and certifies all others as at least $U$. Then there is a terminal $t$ with $\mathrm{val}(t)<U$ such that:
--
--   1. $\mathrm{val}(t)\le\mathrm{val}(s)$ for every terminal $s$;
--   2. a minimum side $X$ of $t$ is a global rooted optimum: $f(X)\le f(Y)$ for every nonempty $Y$ avoiding $r$.
--
--   In the paper: "If it reports any value below $U$, its cheapest reported cut is globally optimal for the rooted problem: it is the least over all terminals below $U$ and every other terminal value is at least $U$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, proof of Corollary 4.2: 'If it reports any value below U, its cheapest reported cut is globally optimal for the rooted problem: it is the least over all terminals below U and every other terminal value is at least U. Return it.'

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem cheapest_reported_optimal {V : Type} [DecidableEq V] (r : V) (f : Finset V → ℝ) (T : Finset V)
    (val : V → ℝ) (U : ℝ)
    -- every nonroot vertex is a terminal
    (hT : ∀ v, v ≠ r → v ∈ T)
    -- val t is the pair value of t: a lower bound for sides containing t, and attained
    (hlb : ∀ t ∈ T, ∀ X : Finset V, t ∈ X → r ∉ X → val t ≤ f X)
    (hatt : ∀ t ∈ T, ∃ X : Finset V, t ∈ X ∧ r ∉ X ∧ f X = val t)
    -- the batch reports some value below U
    (hrep : ∃ t ∈ T, val t < U) :
    ∃ t ∈ T, val t < U ∧
      -- the cheapest reported value is the least over all terminals
      (∀ s ∈ T, val t ≤ val s) ∧
      -- and its cut is a global rooted optimum
      ∃ X : Finset V, t ∈ X ∧ r ∉ X ∧ f X = val t ∧
        ∀ Y : Finset V, r ∉ Y → Y.Nonempty → f X ≤ f Y := by sorry

end ChenCapacityTerminals.Exact.Sched
