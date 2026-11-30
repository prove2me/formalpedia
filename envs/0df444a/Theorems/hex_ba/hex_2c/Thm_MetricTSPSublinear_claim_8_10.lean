-- Prove2me | Theorems.hex_ba.hex_2c.Thm_MetricTSPSublinear_claim_8_10
-- name    : MetricTSPSublinear.claim_8_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:10:59.300169+00:00
-- url     : https://prove2.me/theorems/ba2c5371-9270-4277-ac07-4c79c33139a0
-- title:
--   Claim 8.10: the local tree of an undamaged cell satisfies constraints (9)
-- statement:
--   **Claim 8.10** of Azarmehr–Behnezhad: the local tree built for an undamaged regular cell satisfies the cell constraints (9) and the leaf condition.
--
--   **The local tree.** The tree $t$ lives on the nodes $\{0,\dots,N\}$.
--
--   1. *Spine.* The nodes $0,1,\dots,L$ form a path with $\mathrm{par}(i)=i-1$; node $0$ stands for the port $p_1$ and node $L$ for the port $p_2$.
--   2. *Spine weights.* Spine edge $i$ carries its aligned weight $b_i\ge0$, except on the two guard segments ($i\le g_1$ and $i>g_2$), where the weight is set to $0$.
--   3. *Hanging forest.* The nodes $>L$ form the surviving hanging forest, with parent pointers $\mathrm{par}(x)<x$ and edge weights $h_x\ge0$.
--
--   Let $B(i)=\sum_{z\le i}b_z$ and $A(i)=\sum_{z\le i}a_z$, where $a_i\ge b_i$ is the core weight of spine edge $i$.
--
--   **Points.** Each point $v$ of the cell is placed at a node $e_v$. Its core image sits at position $\mathrm{pos}(v)\le L$ of the interval, and its attachment $\mathrm{att}(v)$ is the spine node reached from $e_v$ going up.
--
--   **Hypotheses.** For all points $u,v$ of the cell:
--
--   1. *Undamaged:* $B(g_1)\ge 3r$ and $B(L)-B(g_2)\ge 3r$, where $r\ge0$ and $g_2\le L$.
--   2. *Alignment:* $|B(\mathrm{att}(v))-B(\mathrm{pos}(v))|\le r$.
--   3. *Height:* the hanging depth of $e_v$ is at most $r$. It is $0$ when $v$ is guarded, i.e. $A(\mathrm{pos}(v))\le 6r$ or $A(L)-A(\mathrm{pos}(v))\le 6r$.
--   4. *Domination:* (hanging distance between $e_u$ and $e_v$) $+\ |B(\mathrm{att}(u))-B(\mathrm{att}(v))|\le d(u,v)$.
--   5. *Pruning:* every childless hanging node carries a point.
--
--   **Claim.** The tree $t$ satisfies:
--   $$d_t(e_u,e_v)\le d(u,v),\qquad d_t(e_v,p_1)\le A(\mathrm{pos}(v))=d_C(q_v,p_1),\qquad d_t(e_v,p_2)\le A(L)-A(\mathrm{pos}(v))=d_C(q_v,p_2),$$
--   $$d_t(p_1,p_2)\le A(L)=d_C(p_1,p_2),$$
--   and every leaf of $t$ carries a point of the cell or is one of the two ports.
--
--   These are exactly the constraints (9) that a local solution must satisfy for the gluing argument (Claim 6.1). Together with the weight bound, this proves Lemma 8.8.
--
--   **Formalization Note** The tree is `MTSPRC.regTree` from the published definition module `MTSPR_MATH2`, with `MTSPRC.lnode hL` the node $L$. The points of the cell are given by a predicate `inP`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, Claim 8.10 and its proof (pp.28-29); constraints (9) of Section 6

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_10 {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)
    (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
    (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (hL : L ≤ N)
    (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)
    {n : ℕ} (d : Fin n → Fin n → ℝ) (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z)
    (r : ℝ) (hr : 0 ≤ r) (hg₂ : g₂ ≤ L)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂)
    (inP : Fin n → Prop) (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ L)
    (halign : ∀ v, inP v → |MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val - MTSPRC.ps b (pos v)| ≤ r)
    (hdepth : ∀ v, inP v → MTSPRC.depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, inP v → (MTSPRC.ps a (pos v) ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a (pos v) ≤ 6 * r) →
      MTSPRC.depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, inP u → inP v →
      ∑ z ∈ symmDiff (MTSPRC.hang par hpar L (ev u)) (MTSPRC.hang par hpar L (ev v)), hw z +
        |MTSPRC.ps b (MTSPRC.foot par hpar L (ev u)).val - MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, inP v ∧ ev v = x) :
    (∀ u v, inP u → inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev u) (ev v) ≤ d u v) ∧
    (∀ v, inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) 0 ≤ MTSPRC.ps a (pos v)) ∧
    (∀ v, inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) (MTSPRC.lnode hL) ≤
      MTSPRC.ps a L - MTSPRC.ps a (pos v)) ∧
    (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (MTSPRC.lnode hL) ≤ MTSPRC.ps a L ∧
    (∀ c, (∀ y₁ y₂, (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.Adj c y₁ →
        (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, inP v ∧ ev v = c) ∨ c = 0 ∨ c = MTSPRC.lnode hL) := by sorry

end MetricTSPSublinear
