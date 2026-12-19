-- Prove2me | Theorems.hex_ce.hex_dd.Thm_ChoresWMMS_canonical_strict_halving
-- name    : ChoresWMMS.canonical_strict_halving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:02.946391+00:00
-- url     : https://prove2.me/theorems/cedd8646-54a0-5ac8-a46f-88ac239cab27
-- title:
--   Canonical instances: $x>y$ implies $x\ge 2y$ for weights and costs
-- statement:
--   Strict comparisons in a canonical instance lose at least a factor $2$ (used in Claims 3 and 6).
--
--   Let $I=(N,M,w,v)$ be a canonical instance (Definition 2). Every weight $w_l$ and every cost $v_i(e)$ then has the form $w_1/2^p$ for some integer $p\ge0$. Consequently, for all agents $i,j,k,l$ and items $e,e'$:
--
--   1. if $v_i(e)>w_l$ then $v_i(e)\ge 2w_l$;
--   2. if $v_i(e)<w_l$ then $w_l\ge 2v_i(e)$;
--   3. if $v_i(e)>v_j(e')$ then $v_i(e)\ge 2v_j(e')$;
--   4. if $w_k>w_l$ then $w_k\ge 2w_l$.
--
--   Item 1 is also part of [canonical_dyadic_gap](p2m:theorem/eae7891e-8135-5bb8-bc01-73ff3d9d8f95); items 2-4 extend the gap to every pair of weights and costs. This is the property of canonical instances invoked in the analysis of Algorithm 1. In Claim 6, $v_i(e_s)>v^\star_i(e_s)=w_p$ "implies $v_i(e_s)\ge 2w_p$". In Claim 3 and the refined bound (1), an item that is cheaper for the earlier agent costs her at most half of what it costs the later agent.
-- source:
--   Li, Wang, Xing, Constant Weighted Maximin Share Approximations for Chores (arXiv:2510.06581v2), Definition 2, pp. 7-8 (w_i = w_1/2^p, v_i(e) = w_1/2^p); used in the proof of Claim 6, p. 12: 'Since v_i(e_s) > v*_i(e_s), the definition of canonical instance implies that v_i(e_s) ≥ 2w_p', and before Eq. (1), p. 11: 'Due to the construction of the canonical instance, v_{r_i}(e_j) ≤ (1/2) v_{r_i′}(e_j)'.

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

theorem canonical_strict_halving {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) :
    (∀ (i : Fin n) (e : Fin m) (l : Fin n), I.w l < I.v i e → 2 * I.w l ≤ I.v i e) ∧
    (∀ (i : Fin n) (e : Fin m) (l : Fin n), I.v i e < I.w l → 2 * I.v i e ≤ I.w l) ∧
    (∀ (i j : Fin n) (e e' : Fin m), I.v j e' < I.v i e → 2 * I.v j e' ≤ I.v i e) ∧
    (∀ (k l : Fin n), I.w l < I.w k → 2 * I.w l ≤ I.w k) := by sorry

end ChoresWMMS
