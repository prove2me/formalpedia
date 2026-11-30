-- Prove2me | Theorems.hex_a6.hex_f3.Thm_MetricTSPSublinear_discard_step
-- name    : MetricTSPSublinear.discard_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:07:38.2802+00:00
-- url     : https://prove2.me/theorems/a6f3dcb6-cfef-586b-be3a-d00e25848e7f
-- title:
--   Discard step of the peeling phase: $|X'|\le\varepsilon U^*$
-- statement:
--   The **discard step** of the peeling phase in Section 9.2.2 of Azarmehr–Behnezhad.
--
--   **Setting.** Let $H$ be a finite simple graph on a vertex set $W$: the conflict graph after removing the peeled set $X$. Let $E\subseteq W$ be the surviving segments. For $e\in E$, let $D(e)\ge0$ be its number of potential conflicts outside $X$. Suppose
--   $$
--   \sum_{e\in E}D(e)\;\le\;B,
--   $$
--   where $B=\Delta|U|$ in the paper. Let $\varepsilon U^*>0$, and discard every segment with too many potential conflicts:
--   $$
--   X'=\Big\{e\in E:\ D(e)>\frac{B}{\varepsilon U^*}\Big\}.
--   $$
--
--   **Claim.**
--
--   1. At most $\varepsilon U^*$ segments are discarded: $|X'|\le\varepsilon U^*$.
--   2. Removing them lowers the maximum matching size by at most $\varepsilon U^*$:
--   $$
--   \mu(H)\;\le\;\mu(H\setminus X')+\varepsilon U^*.
--   $$
--
--   In the paper: "We discard any segment $e$ with $D(e)>\Delta|U|/(\varepsilon U^*)$ … Observe that after removing $X'$, the size of the maximum matching decreases by at most $|X'|\le\varepsilon U^*$, which is negligible for our purposes." The discard bounds the number of potential conflicts per segment, which makes the adjacency lists of the sparsified conflict graph cheap to compute (Claim 9.8).
--
--   **Formalization Note** $\mu$ is `GraphMatching.matchingNumber`, and $H\setminus X'$ is `MTSPPL.delVerts H X'` (all edges at vertices of $X'$ deleted), from the published definition module `MTSPR_MATH1`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, Peeling Phase, the discard step (p.39)

import Mathlib
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open scoped Classical

namespace MetricTSPSublinear

theorem discard_step {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (E : Finset W) (D : W → ℝ) (hD : ∀ e, 0 ≤ D e) (B εU : ℝ) (hεU : 0 < εU)
    (hsum : ∑ e ∈ E, D e ≤ B) :
    ((E.filter (fun e => B / εU < D e)).card : ℝ) ≤ εU ∧
    (GraphMatching.matchingNumber H : ℝ) ≤
      (GraphMatching.matchingNumber (MTSPPL.delVerts H (E.filter (fun e => B / εU < D e))) : ℝ) + εU := by sorry

end MetricTSPSublinear
