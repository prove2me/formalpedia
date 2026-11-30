-- Prove2me | Theorems.hex_d4.hex_17.Thm_MetricTSPSublinear_lemma_4_3_charging
-- name    : MetricTSPSublinear.lemma_4_3_charging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:53:44.559673+00:00
-- url     : https://prove2.me/theorems/d4179322-53e9-5f59-aa14-ae92ed8e9b3e
-- title:
--   Lemma 4.3: overlap edges weigh at most $D$
-- statement:
--   The charging inequality in the proof of **Lemma 4.3** of Azarmehr–Behnezhad: "Let $W$ be the sum of the path lengths on $F$, that is, the total charge … $W\le M$ … Let $E_1$ be the edges of $F$ that have been charged exactly once, and let $E_2$ denote the remainder of the edges … Then, it holds that: $W\ge w_F(E_1)+2w_F(E_2)=w(F)+w_F(E_2)$, and rearranging gives $w_F(E_2)\le W-w(F)\le M-K=D$." The proof then deletes the overlap edges $E_2$ and obtains a shortening of weight $w(F)-w_F(E_2)\ge K-D$.
--
--   **Setting.**
--
--   1. $F$ is an optimal dominated Steiner tree with finitely many edges, nonnegative weights $w_F(e)$, and total weight $w(F)=K$.
--   2. Each MST edge $(u,v)$ is mapped to its $u$–$v$ path in $F$. Edge $e$ of $F$ lies on $c(e)\ge1$ of these paths (the paths cover $F$).
--   3. The total charge satisfies $W=\sum_ec(e)\,w_F(e)\le M$, by domination.
--   4. $E_1=\{e:c(e)=1\}$ and $E_2=\{e:c(e)\ge2\}$.
--
--   **Claim.**
--   $$w_F(E_2)\le M-K=D,\qquad w_F(E_1)\ge K-D .$$
--
--   The second inequality is the weight of the Steiner tree $F'$ obtained by zeroing the overlap edges. It gives the MST shortening $T_0$ of Lemma 4.3 with $w(T_0)\ge K-D=M-2D$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 4.2, proof of Lemma 4.3, first paragraph (p.14)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_4_3_charging {Ed : Type} [Fintype Ed] (w : Ed → ℝ) (c : Ed → ℕ) (M K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 1 ≤ c e)
    (hW : ∑ e, (c e : ℝ) * w e ≤ M) (hK : ∑ e, w e = K) :
    ∑ e ∈ Finset.univ.filter (fun e => 2 ≤ c e), w e ≤ M - K ∧
    K - (M - K) ≤ ∑ e ∈ Finset.univ.filter (fun e => c e = 1), w e := by sorry

end MetricTSPSublinear
