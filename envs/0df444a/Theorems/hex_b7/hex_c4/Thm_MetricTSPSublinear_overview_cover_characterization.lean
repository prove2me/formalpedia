-- Prove2me | Theorems.hex_b7.hex_c4.Thm_MetricTSPSublinear_overview_cover_characterization
-- name    : MetricTSPSublinear.overview_cover_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:56:54.038542+00:00
-- url     : https://prove2.me/theorems/b7c4568f-d4c0-55c8-b4ef-e7ce6a4de3b7
-- title:
--   Sec 2.4: rooted shortening is dominated $\iff$ conflicts covered and depth $\le d(u,v)$
-- statement:
--   The corrected form of the vertex-cover characterization in the **overview (Section 2.4, Dominated Subtrees)** of Azarmehr–Behnezhad, for a single pair of vertices.
--
--   The overview says: "at least one of $e_1$ and $e_2$ must be erased to achieve domination by the metric, since if neither is erased, then $d_{T_\cup}(u,r)$ and $d_{T_\cup}(v,r)$ would be at least $i$ and $j$, respectively." Here $e_1$ is the $i$-th unit segment on the path from $u\in T_1$ to the root $r$, $e_2$ is the $j$-th unit segment on the path from $v\in T_2$ to $r$, and they conflict when $i+j>d(u,v)$. Shortenings erase segments forming a rooted subtree.
--
--   **Setting.** The path from $u$ to $r$ has $h_u$ unit segments, numbered $1,\dots,h_u$ starting at $u$. Since the erased segments form a rooted subtree, the kept segments are the first $a_u\le h_u$ of them, so $d_{T_\cup}(u,r)=a_u$. Likewise $v$ has $h_v$ segments of which the first $a_v\le h_v$ are kept, and $d_{T_\cup}(u,v)=a_u+a_v$. Let $D=d(u,v)$.
--
--   **Claim.**
--   $$a_u+a_v\le D\iff\Bigl(\forall\,1\le i\le h_u,\ 1\le j\le h_v:\ i+j>D\Rightarrow i>a_u\ \text{or}\ j>a_v\Bigr)\ \wedge\ a_u\le D\ \wedge\ a_v\le D .$$
--
--   So domination of the pair is equivalent to covering all its conflicts together with the depth conditions $a_u\le d(u,v)$ and $a_v\le d(u,v)$. The depth conditions cannot be dropped (`overview_cover_gap`). In the main text they appear as the constraints $d_t(v,o)\le d(v,x)$ for $x\notin F$ in (10).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.4 overview (Dominated Subtrees, Figure 2.4), conflict condition i + j > d(u,v) and 'at least one of e1 and e2 must be erased to achieve domination' (pp.8-9); depth constraint as in (10)

import Mathlib.Data.Real.Basic

namespace MetricTSPSublinear

theorem overview_cover_characterization (hu hv au av : ℕ) (hau : au ≤ hu) (hav : av ≤ hv) (D : ℝ) :
    ((au : ℝ) + av ≤ D) ↔
      ((∀ i j : ℕ, 1 ≤ i → i ≤ hu → 1 ≤ j → j ≤ hv → D < (i : ℝ) + j → au < i ∨ av < j) ∧
        (au : ℝ) ≤ D ∧ (av : ℝ) ≤ D) := by sorry

end MetricTSPSublinear
