-- Prove2me | Theorems.hex_90.hex_a5.Thm_CollectiveTreeExploration_Async_Aux_fork_bound
-- name    : CollectiveTreeExploration.Async.Aux.fork_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:15.639128+00:00
-- url     : https://prove2.me/theorems/90a5198f-08a0-5ef8-a9bb-02e1ed5b9740
-- title:
--   Fork inequality for the fractional minimizer
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game, $k\ge2$, $\varepsilon=\log(4/3)/\log(2k)$, and let $y$ be the minimizer of the multiscale power regularizer $\Phi_T$. Fork a leaf $l$ into $m\ge 2$ new children with common edge length $\delta\in(0,1]$, giving the tree $T'$ with minimizer $y'$. Assume every leaf of $T$ has $y_\ell\ge 1/2$, and every leaf of the forked tree with common child length $s$ has mass at least $1/2$ for every $s\in(0,\delta]$.
--
--   Then the transport distance in the forked tree between $y$ (whose mass at $l$ now sits on an internal vertex) and $y'$ satisfies
--
--   $$\mathrm{OT}_{d'}(y,y')\ \le\ \frac{32\log(2k)}{\varepsilon}\,\bigl(\Phi_{T'}(y')-\Phi_T(y)\bigr).$$
--
--   This is (Fork Eq.) of Section 3.5, which shows that inequality (6) of Proposition 3.3 is preserved by forks.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, §3.5 p.13 (Fork Eq.)

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- (Fork Eq.) (§3.5, p.13): when a leaf `l` of a game tree is forked into `m ≥ 2` children of
common length `δ ∈ (0, 1]`, and every leaf keeps fractional mass at least `1/2` before the fork and
along the interpolation (common child length `s ∈ (0, δ]`), the transport of the fractional
minimizer (measured in the forked tree) is at most `(32 log(2k)/ε) ΔΦ`. -/
theorem fork_bound (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l m : ℕ)
    (hl : l ∈ T.leaves) (hm : 2 ≤ m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ)
    (hyf : ∀ s ∈ Set.Ioc (0 : ℝ) δ, ∀ ℓ ∈ (T.fork l m s).leaves,
      (1 / 2 : ℝ) ≤ (T.fork l m s).fracMin k ℓ) :
    (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.fork l m δ).Phi k ((T.fork l m δ).fracMin k) - T.Phi k (T.fracMin k)) := by sorry

end CollectiveTreeExploration.Async.Aux
