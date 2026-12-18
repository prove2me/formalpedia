-- Prove2me | Theorems.hex_c5.hex_8c.Thm_PriorAgnosticAgg_fAlpha_mono_left
-- name    : PriorAgnosticAgg.fAlpha_mono_left
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:38:27.273005+00:00
-- url     : https://prove2.me/theorems/c58cd92e-89fd-535e-beae-911077187e51
-- title:
--   The log-odds aggregator $f_\alpha$ is monotone in each report
-- statement:
--   Let $\alpha>0$ and let $f_\alpha$ be the log-odds aggregation function of Definition 3.1:
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}},$$
--   extended to the boundary of $[0,1]^2$ by the extended log-odds convention. For all reports $x\le y$ in $[0,1]$ and every $z\in[0,1]$,
--   $$f_\alpha(x,z)\le f_\alpha(y,z).$$
--   Since $f_\alpha$ is symmetric, it is nondecreasing in each report.
--
--   This is the ordering property that Section 3.1 uses to motivate $f_\alpha$. The universal map $x\mapsto\ln\frac{x}{1-x}$ preserves the principle that higher reports mean stronger evidence for the high state. The aggregator then adds this evidence, so a higher report from either expert never lowers the aggregate forecast. The property holds on the whole square, including the boundary values $0$, $1$ and $\tfrac12$ (the last for the probability-zero conflicting pair).
-- source:
--   arXiv:2604.24517v2, Definition 3.1 and the discussion 'Why f_alpha may work for unknown Theta', pp. 8-9 (the map x -> ln(x/(1-x)) preserves the ordering 'higher reports => stronger evidence for the high state')

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem fAlpha_mono_left (α : ℝ) (hα : 0 < α) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) :
    fAlpha α x z ≤ fAlpha α y z := by sorry
end PriorAgnosticAgg
