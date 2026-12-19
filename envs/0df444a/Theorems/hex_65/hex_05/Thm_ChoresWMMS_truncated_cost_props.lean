-- Prove2me | Theorems.hex_65.hex_05.Thm_ChoresWMMS_truncated_cost_props
-- name    : ChoresWMMS.truncated_cost_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:49:44.789313+00:00
-- url     : https://prove2.me/theorems/65057749-ece6-5ca1-be7d-87c9e2091c8b
-- title:
--   Truncated cost $v(S)^u=\sum_{e\in S}\max\{v(e),u\}$: basic properties (Claims 7–8)
-- statement:
--   This records the elementary properties of the truncated cost introduced before Claim 7 (Section 4.2).
--
--   For a nonnegative cost function $v$ on items and a level $u\ge0$, the paper defines
--   $$v(e)^u=\max\{v(e),u\},\qquad v(S)^u=\sum_{e\in S}v(e)^u .$$
--   For all finite item sets $S$ and $T$ and all $0\le u\le u'$:
--
--   1. $v(S)\le v(S)^u$;
--   2. $|S|\cdot u\le v(S)^u$;
--   3. $v(S)^u\le v(S)+|S|\cdot u$;
--   4. $v(S)^u\le v(S)^{u'}$ (monotone in the level);
--   5. if $S$ and $T$ are disjoint, $v(S\cup T)^u=v(S)^u+v(T)^u$.
--
--   Item 1 is the first inequality of Claim 7, $v^\star_{r_1}([1,L_{r_2}])\le v^\star_{r_1}([1,L_{r_2}])^{w_{r_2}}$, which the paper calls "immediate from the definition of $v(\cdot)^u$". It also gives the first inequality in (2) of Claim 8. Items 2–5 are how the truncated cost is used to estimate $v^\star_{r_i}([d_{r_i}+1,d_{r_{i+1}}])^{w_{r_{i+1}}}$: it is at least the number of items times the level, it exceeds the true cost by at most that amount, and it adds over the disjoint intervals.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 13: 'Define function v(e)^u = max{v(e), u} and v(S)^u = sum_{e in S} v(e)^u'; p. 13, Claim 7: 'v*_{r_1}([1, L_{r_2}]) <= v*_{r_1}([1, L_{r_2}])^{w_{r_2}} ... The first inequality is immediate from the definition of v(.)^u'; p. 15, inequality (2) of Claim 8

import Mathlib

namespace ChoresWMMS

open Finset

theorem truncated_cost_props {M : Type} (v : M → ℝ) (hv : ∀ e, 0 ≤ v e) (S T : Finset M) (u u' : ℝ)
    (hu : 0 ≤ u) (huu : u ≤ u') [DecidableEq M] (hST : Disjoint S T) :
    ∑ e ∈ S, v e ≤ ∑ e ∈ S, max (v e) u ∧
    (S.card : ℝ) * u ≤ ∑ e ∈ S, max (v e) u ∧
    ∑ e ∈ S, max (v e) u ≤ ∑ e ∈ S, v e + (S.card : ℝ) * u ∧
    ∑ e ∈ S, max (v e) u ≤ ∑ e ∈ S, max (v e) u' ∧
    ∑ e ∈ S ∪ T, max (v e) u = ∑ e ∈ S, max (v e) u + ∑ e ∈ T, max (v e) u := by sorry

end ChoresWMMS
