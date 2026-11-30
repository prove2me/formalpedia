-- Prove2me | Theorems.hex_5e.hex_3a.Thm_MetricTSPSublinear_lemma_8_8
-- name    : MetricTSPSublinear.lemma_8_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:16:16.844089+00:00
-- url     : https://prove2.me/theorems/5e3ae236-dc47-55f6-a78f-ecf46f9c7cab
-- title:
--   Lemma 8.8: $K_P\ge w(P)-w(B\cap P)-12r+R_P-G_P$ for undamaged regular cells
-- statement:
--   **Lemma 8.8** of Azarmehr–Behnezhad (undamaged regular cells), in the discrete model of an interval cell: for every undamaged regular cell $P$,
--   $$K_P\;\ge\; w(P)-w(B\cap P)-12r+R_P-G_P .$$
--
--   **Model of the cell.** $P$ is an interval cell of the core $C$ (a weighted tree on nodes $\{0,\dots,m-1\}$ with metric $d_C$) with exactly two ports $p_1\ne p_2$. Its local tree lives on the nodes $\{0,\dots,N\}$:
--
--   1. *Spine.* The nodes $0,1,\dots,L$ form the interval, with $\mathrm{par}(i)=i-1$; node $0$ is $p_1$ and node $L$ is $p_2$. Spine edge $i$ has core weight $a_i$ and aligned (core $C^*$) weight $b_i$, with $0\le b_i\le a_i$. Write $A(i)=\sum_{z\le i}a_z$ and $B(i)=\sum_{z\le i}b_z$, so that $w(P)=A(L)=d_C(p_1,p_2)$ and $w(P)-w(B\cap P)=B(L)$.
--   2. *Surviving hanging forest.* The nodes $>L$ carry edges of weight $h_x\ge0$ to their parents $\mathrm{par}(x)<x$, and $R_P-G_P=\sum_{x>L}h_x$ is their total weight.
--   3. *Guard segments.* These are the spine prefix up to $g_1$ and the suffix after $g_2$. Each has core length at most $6r$, i.e. $A(g_1)\le 6r$ and $A(L)-A(g_2)\le6r$. *Undamaged* means that each keeps aligned weight at least $3r$: $B(g_1)\ge3r$ and $B(L)-B(g_2)\ge3r$.
--   4. *Points.* Each point $v$ of $P$ is placed at a node $e_v$, its core image $q_v$ sits at position $\mathrm{pos}(v)$ on the interval (so $d_C(q_v,p_1)=A(\mathrm{pos}(v))$ and $d_C(q_v,p_2)=A(L)-A(\mathrm{pos}(v))$), and its attachment $\mathrm{att}(v)$ is the spine node reached from $e_v$ going up.
--
--   **Hypotheses from the paper's construction.** For points $u,v$ of $P$:
--
--   1. *Alignment:* $|B(\mathrm{att}(v))-B(\mathrm{pos}(v))|\le r$.
--   2. *Height:* the hanging depth of $e_v$ is at most $r$, and it is $0$ for guarded points, i.e. those whose $q_v$ is within core distance $6r$ of a port.
--   3. *Domination of the glued tree:* the hanging distance between $e_u$ and $e_v$ plus $|B(\mathrm{att}(u))-B(\mathrm{att}(v))|$ is at most $d(u,v)$.
--   4. *Pruning:* every childless hanging node carries a point of $P$.
--
--   **Lemma.** Zero the guard segments and keep the aligned weights on the rest of the spine, together with the surviving hanging forest. The resulting tree is a feasible local solution of $P$: it satisfies constraints (9), with the ports placed at the two ends of the spine. Its weight is at least $B(L)-12r+\sum_{x>L}h_x$. Consequently every upper bound $K_P$ on the weights of feasible local solutions satisfies
--   $$K_P\;\ge\;B(L)-12r+\sum_{x>L}h_x\;=\;w(P)-w(B\cap P)-12r+R_P-G_P .$$
--
--   This is the lower bound for the local solutions of the undamaged regular cells used in the proof of Lemma 8.3 and hence of Lemma 8.1. Claim 8.9 (surviving parts attach inside $P$) and Claim 8.10 (constraints (9)) are the two steps of its proof.
--
--   **Formalization Note** The local tree is the parent-array tree `MTSPRC.regTree` and the prefix sums are `MTSPRC.ps`, from the published definition module `MTSPR_MATH2`. The paper's geometric hypotheses (alignment, height bound, domination) are stated explicitly in terms of these prefix sums.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, Lemma 8.8 (p.27) with Claims 8.9 and 8.10 (pp.27-29)

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_8_8 {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)
    (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
    (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (hL : L ≤ N)
    (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)
    {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) (P : ι) (p₁ p₂ : Fin m)
    (hp₁ : MTSPGL.IsPort cellNodes P p₁) (hp₂ : MTSPGL.IsPort cellNodes P p₂) (hp₁₂ : p₁ ≠ p₂)
    (hports : ∀ p, MTSPGL.IsPort cellNodes P p → p = p₁ ∨ p = p₂)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hr : 0 ≤ r) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : MTSPRC.ps a g₁ ≤ 6 * r) (hlen₂ : MTSPRC.ps a L - MTSPRC.ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂)
    (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hK₁ : ∀ v, cell v = P → K.dist (q v) p₁ = MTSPRC.ps a (pos v))
    (hK₂ : ∀ v, cell v = P → K.dist (q v) p₂ = MTSPRC.ps a L - MTSPRC.ps a (pos v))
    (hK₁₂ : K.dist p₁ p₂ = MTSPRC.ps a L)
    (hpos : ∀ v, cell v = P → pos v ≤ L)
    (halign : ∀ v, cell v = P →
      |MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val - MTSPRC.ps b (pos v)| ≤ r)
    (hdepth : ∀ v, cell v = P → MTSPRC.depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, cell v = P → (MTSPRC.ps a (pos v) ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a (pos v) ≤ 6 * r) →
      MTSPRC.depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, cell u = P → cell v = P →
      ∑ z ∈ symmDiff (MTSPRC.hang par hpar L (ev u)) (MTSPRC.hang par hpar L (ev v)), hw z +
        |MTSPRC.ps b (MTSPRC.foot par hpar L (ev u)).val - MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, cell v = P ∧ ev v = x) :
    MTSPRC.Feasible d K q cellNodes cell P (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0) ev
        (fun p => if p = p₁ then 0 else MTSPRC.lnode hL) ∧
    MTSPRC.ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
        (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).w e ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      MTSPRC.ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤ KP := by sorry

end MetricTSPSublinear
