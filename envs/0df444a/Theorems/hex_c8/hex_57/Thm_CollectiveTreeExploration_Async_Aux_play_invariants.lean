-- Prove2me | Theorems.hex_c8.hex_57.Thm_CollectiveTreeExploration_Async_Aux_play_invariants
-- name    : CollectiveTreeExploration.Async.Aux.play_invariants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:28.432151+00:00
-- url     : https://prove2.me/theorems/c8570e97-104d-5f45-bf64-65ceb338b803
-- title:
--   Invariants of the power-regularizer tree-mining strategy along a play
-- statement:
--   Fix $k\ge 2$ and consider any play of the continuous tree-mining game in which the player uses the strategy of Section 3.1 (tracking the minimizer $y(t)$ of the multiscale power regularizer with repairs, even fork splits and evacuation on deletion). For every event of the play:
--
--   1. before the event the tree is a tree of the game (positive edge lengths, every non-root internal vertex has at least two children), and the fractional minimizer satisfies $y_\ell\ge 1/2$ at every leaf $\ell$;
--   2. if the event is the elongation of a leaf $l$ for a duration $\tau$, then $y_l(s)\ge 1/2$ for all $0\le s<\tau$, where $y(s)$ is the minimizer of the tree elongated by $s$;
--   3. if the event is a fork of a leaf $l$ into $m$ children, the fork length $\delta$ chosen by the strategy lies in $(0,1]$, and for every $s\in(0,\delta]$ every leaf of the tree forked with common child length $s$ carries fractional mass at least $1/2$.
--
--   These are the parts of invariant (I) of Proposition 3.2 used in the proof of Proposition 3.3.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, Proposition 3.2 (p.7) and its proof in Appendix A (p.15)

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Invariants of the CTM strategy of §3.1 along every play (Proposition 3.2 and its proof,
Appendix A, p.15): before every event the tree is a game tree whose fractional minimizer has mass
at least `1/2` at every leaf; during an elongation of `l` for a duration `τ` the leaf `l` keeps mass
at least `1/2` before time `τ`; at a fork the chosen length `δ` lies in `(0, 1]` and every leaf of
the forked tree with common child length `s ∈ (0, δ]` has mass at least `1/2`. -/
theorem play_invariants (k : ℕ) (hk : 2 ≤ k) (es : List Event) (recs : List StepRecord)
    (h : ctmRun (powerStrategy k) es = some recs) :
    ∀ r ∈ recs, r.before.tree.IsGameTree ∧
      (∀ ℓ ∈ r.before.tree.leaves, (1 / 2 : ℝ) ≤ r.before.tree.fracMin k ℓ) ∧
      (∀ l τ, r.event = Event.elong l τ →
        ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (r.before.tree.elongAt l s).fracMin k l) ∧
      (∀ l m, r.event = Event.fork l m →
        0 < r.before.tree.forkLength k l m r.before.x ∧ r.before.tree.forkLength k l m r.before.x ≤ 1 ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) (r.before.tree.forkLength k l m r.before.x),
          ∀ ℓ ∈ (r.before.tree.fork l m s).leaves,
            (1 / 2 : ℝ) ≤ (r.before.tree.fork l m s).fracMin k ℓ) := by sorry

end CollectiveTreeExploration.Async.Aux
