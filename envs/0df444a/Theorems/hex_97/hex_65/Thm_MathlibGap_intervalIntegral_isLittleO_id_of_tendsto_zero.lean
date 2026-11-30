-- Prove2me | Theorems.hex_97.hex_65.Thm_MathlibGap_intervalIntegral_isLittleO_id_of_tendsto_zero
-- name    : MathlibGap.intervalIntegral_isLittleO_id_of_tendsto_zero
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T16:16:55.180938+00:00
-- url     : https://prove2.me/theorems/97656f78-1668-44ff-b392-41145b9a1f4a
-- title:
--   If $h(t)\to0$ then $\int_a^T h=o(T)$
-- statement:
--   Let $a\in\mathbb R$ and let $h:\mathbb R\to\mathbb R$ be integrable on every interval between $a$ and $T$. If $h(t)\to0$ as $t\to+\infty$, then
--
--   $$\int_a^T h(t)\,dt=o(T)\qquad(T\to+\infty).$$
--
--   This is the Cesàro mean theorem for integrals. Given $\varepsilon>0$, choose $T_1\ge a$ with $|h|\le\varepsilon/2$ beyond $T_1$; then $\int_a^{T_1}h$ is a constant and $\left|\int_{T_1}^Th\right|\le\tfrac\varepsilon2(T-T_1)$. Mathlib's little-o lemmas for interval integrals are stated at finite points (via `FTCFilter`) and do not cover $T\to+\infty$. It turns a pointwise limit $f(t)\to c$ into the asymptotic $\int_a^Tf=cT+o(T)$.
-- source:
--   G. H. Hardy, Divergent Series, Oxford 1949, §5.4 (Cesàro means of integrals); standard.

import Mathlib
open Asymptotics

namespace MathlibGap

theorem intervalIntegral_isLittleO_id_of_tendsto_zero {h : ℝ → ℝ} (a : ℝ)
    (hint : ∀ T, IntervalIntegrable h MeasureTheory.volume a T)
    (hlim : Filter.Tendsto h Filter.atTop (nhds 0)) :
    (fun T => ∫ t in a..T, h t) =o[Filter.atTop] (fun T : ℝ => T) := by sorry

end MathlibGap
