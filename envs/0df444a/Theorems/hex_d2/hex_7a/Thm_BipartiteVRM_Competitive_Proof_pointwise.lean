-- Prove2me | Theorems.hex_d2.hex_7a.Thm_BipartiteVRM_Competitive_Proof_pointwise
-- name    : BipartiteVRM.Competitive.Proof.pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:49.412004+00:00
-- url     : https://prove2.me/theorems/d27abfbb-1652-4e50-95d0-f94c8854dd7d
-- title:
--   Pointwise charging inequality at a stable time
-- statement:
--   Fix $\gamma>1$, a tie rule, an input, a minimum $D$-cost perfect matching $M^*$, and a stable time $t$. For an edge $e=(p,s)\in M^*$ write $b_e=a_p$. Then the number of free requests at time $t$ satisfies
--
--   $$|R_{\mathrm{free}}(t)|\le\sum_{e=(p,s)\in M^*}\Bigl(\mathbf 1[a_p\le t<a_s]+q^{\max}_e(t)\Bigr),$$
--
--   where $q^{\max}_e(t)=\min\bigl\{1,(\gamma+1)D(e)/(t-b_e)\bigr\}$ if $b_e<t\le b_e+(\gamma+1)\mathrm{OPT}$ and $q^{\max}_e(t)=0$ otherwise.
--
--   The first term bounds the Case 1 charge (each edge charged by at most one request, only between the arrivals of its endpoints) and the second is the bound (4.6) on the Case 2 charge rate.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §4.2–§4.4 (pp. 10–12), the charging scheme, Lemmas 4.2–4.4 and inequality (4.6)

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem pointwise {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ)
    (ht : stable I γ tie t) :
    ((freeAt I γ tie t).card : ℝ) ≤ ∑ e ∈ Mstar,
      ((if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0) +
       (if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
          min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0)) := by sorry

end BipartiteVRM.Competitive.Proof
