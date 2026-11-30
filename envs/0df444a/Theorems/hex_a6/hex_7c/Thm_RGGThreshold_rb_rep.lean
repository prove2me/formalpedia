-- Prove2me | Theorems.hex_a6.hex_7c.Thm_RGGThreshold_rb_rep
-- name    : RGGThreshold.rb_rep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:46.643138+00:00
-- url     : https://prove2.me/theorems/a67c1b0a-19ed-55da-ab3e-26a858e392c5
-- title:
--   Coordinate representation of $G(n,d,p)$
-- statement:
--   Let $n\le d$. For every threshold $\tau$ and every graph $H$ on $[n]$,
--
--   $$\Pr[G(n,d,\tau)=H]=\Pr_t[G_\tau(t)=H],$$
--
--   where on the right $t_{ik}$ ($k<i$) are independent with $t_{ik}\sim\sigma_{d-k}$, $W_{ik}=t_{ik}\prod_{l<k}\sqrt{1-t_{il}^2}$, $W_{ii}=\prod_{l<i}\sqrt{1-t_{il}^2}$, and $G_\tau(t)$ joins $i\neq j$ iff $\langle W_i,W_j\rangle\ge\tau$. Equivalently, the Gram matrix of $n$ independent uniform points of $S^{d-1}$ has the same law as that of the rows of $W$: the Gram–Schmidt coordinates $v_i(s)/r_i(s)$ are independent first coordinates of uniform points of $S^{d-s}$ (Lemma 4.9).
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §4.4, Lemma 4.9 (conditional law of Gram–Schmidt coordinates)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_rep (n d : ℕ) (hnd : n ≤ d) (τ : ℝ) (H : SimpleGraph (Fin n)) :
    (RGGDetect.rggLaw n d τ).real {H} = (tLaw n d).real {t | tGraph τ t = H} := by sorry

end RGGThreshold
