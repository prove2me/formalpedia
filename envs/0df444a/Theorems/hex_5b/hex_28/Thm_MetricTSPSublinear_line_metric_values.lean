-- Prove2me | Theorems.hex_5b.hex_28.Thm_MetricTSPSublinear_line_metric_values
-- name    : MetricTSPSublinear.line_metric_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:42:52.295576+00:00
-- url     : https://prove2.me/theorems/5b28365c-35a7-5838-acdf-dc8d24145f14
-- title:
--   Line metrics: $M=K=\mathrm{TSP}/2=x_{\max}-x_{\min}$
-- statement:
--   Exact values of $M$, $K$ and $\mathrm{TSP}$ for points on a line. For any $n$ distinct reals $x_0,\dots,x_{n-1}$ with the metric $d(i,j)=|x_i-x_j|$, all three quantities are determined by the spread $x_{\max}-x_{\min}$:
--   $$M=K=x_{\max}-x_{\min},\qquad\mathrm{TSP}=2(x_{\max}-x_{\min}).$$
--   This generalizes `path_metric_tight` (equally spaced points $x_i=i$) to arbitrary one-dimensional configurations. One-dimensional instances are the extremal examples for Claims 3.2–3.3 of Azarmehr–Behnezhad, where $\mathrm{TSP}=2K=2M$, so the bound $\mathrm{TSP}\ge2K$ is attained and the factor $2$ in $\mathrm{TSP}\le2M$ is tight.
--
--   **Setting.** Let $x:\{0,\dots,n-1\}\to\mathbb R$ be injective, and let $a,b$ be indices of a minimum and a maximum: $x_a\le x_i\le x_b$ for all $i$. Let $d(i,j)=|x_i-x_j|$.
--
--   **Claim.**
--
--   1. $d$ is a metric.
--   2. $M(d)=x_b-x_a$.
--   3. $K(d)=x_b-x_a$.
--   4. $\mathrm{TSP}(d)=2(x_b-x_a)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11): tightness examples

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem line_metric_values {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (a b : Fin n)
    (ha : ∀ i, x a ≤ x i) (hb : ∀ i, x i ≤ x b) :
    DoublingMST.IsMetric (fun i j => |x i - x j|) ∧
    DoublingMST.mstWeight (fun i j => |x i - x j|) = x b - x a ∧
    cutLP (fun i j => |x i - x j|) Finset.univ = x b - x a ∧
    MetricTSP.tspOpt (fun i j => |x i - x j|) = 2 * (x b - x a) := by
  sorry

end MetricTSPSublinear
