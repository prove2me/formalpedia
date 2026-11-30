-- Prove2me | Theorems.hex_51.hex_1a.Thm_MetricTSPSublinear_claim_9_5_contributions
-- name    : MetricTSPSublinear.claim_9_5_contributions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:43.377594+00:00
-- url     : https://prove2.me/theorems/511ada67-ff66-4548-93be-bb7453c00805
-- title:
--   Claim 9.5: fragment contributions $f_v$ sum to $A$ and satisfy $f_v\le w_T(e_v)$
-- statement:
--   The distribution of fragment contributions used in **Claim 9.5** of Azarmehr–Behnezhad (estimating $A$ by importance sampling).
--
--   **Setting.** Let $V$ be a finite vertex set, and let $\{F\}$ be a finite family of pairwise disjoint *fragments* $F\subseteq V$. Every vertex $v$ carries the weight $w(v)=w_T(e_v)\ge0$ of its parent edge $e_v$, so a fragment has MST weight
--   $$w_T(F)=\sum_{v\in F}w(v).$$
--   Each fragment carries the weight $a_F$ of its discretized shortening, with $0\le a_F\le w_T(F)$. Distribute $a_F$ over the vertices of $F$ proportionally to the parent-edge weights:
--   $$
--   f_v=\frac{w_T(e_v)}{w_T(F)}\,a_F\quad(v\in F),\qquad f_v=0\ \text{ if $v$ lies in no fragment}.
--   $$
--
--   **Claim.**
--
--   1. The contributions sum to $A$:
--   $$\sum_{v\in V}f_v=\sum_F a_F=A.$$
--   2. Every contribution satisfies $0\le f_v\le w_T(e_v)$.
--
--   In the paper: "Observe that the contributions within $F$ sum to $a_F$, and hence $\sum_vf_v=A$", and "$f_v\le w_T(e_v)\le d(v,S_{\mathrm{root}})$". Together with the second inequality, which is the published `rootedMSF_path_bound`, this shows that $b_v=d(v,S_{\mathrm{root}})$ is a valid upper bound for importance sampling (Lemma 3.4), whence the estimate $\widehat A$.
--
--   **Formalization Note** The contribution $f_v$ is written as a sum over all fragments of an `if v ∈ F` term. Division by zero is $0$ in Lean; when $w_T(F)=0$, the hypotheses force $a_F=0$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.1, proof of Claim 9.5 (p.37)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_5_contributions {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (frag : ι → Finset V) (hdisj : ∀ F G, F ≠ G → Disjoint (frag F) (frag G))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a : ι → ℝ) (ha0 : ∀ F, 0 ≤ a F)
    (haw : ∀ F, a F ≤ ∑ v ∈ frag F, w v) :
    (∑ v, ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0)) = ∑ F, a F ∧
    ∀ v, 0 ≤ ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0) ∧
      ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0) ≤ w v := by sorry

end MetricTSPSublinear
