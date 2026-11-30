-- Prove2me | Theorems.hex_7a.hex_9c.Thm_RGGThreshold_rb_er_mass
-- name    : RGGThreshold.rb_er_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:59.319064+00:00
-- url     : https://prove2.me/theorems/7a9cd031-d4e7-55f0-a94f-a3ad29cfd37c
-- title:
--   $G(n,p)$ point masses
-- statement:
--   For $0\le p\le1$ the weights $w(H)=p^{e(H)}(1-p)^{\binom n2-e(H)}$ of $G(n,p)$ are nonnegative, the measure $P_{\mathrm{ER}}$ gives each graph $H$ mass $w(H)$, and $\sum_H w(H)=1$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §1 (definition of $G(n,p)$)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_er_mass (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ H : SimpleGraph (Fin n), 0 ≤ RGGDetect.erWeight p H) ∧
    (∀ H : SimpleGraph (Fin n), (RGGDetect.erLaw n p).real {H} = RGGDetect.erWeight p H) ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H = 1 := by sorry

end RGGThreshold
