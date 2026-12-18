-- Prove2me | Theorems.hex_5d.hex_34.Thm_ScreeningFrontiers_density_type_dist
-- name    : ScreeningFrontiers.density_type_dist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:29.910083+00:00
-- url     : https://prove2.me/theorems/5d34dd77-22c9-58f6-826d-cc46da7040be
-- title:
--   An admissible density defines a type distribution with null endpoints
-- statement:
--   Let $f$ be continuous and positive on $[\underline t, \overline t]$ with $\int_{\underline t}^{\overline t} f = 1$ and $\underline t < \overline t$. Then the measure with density $f$ on $[\underline t, \overline t]$:
--
--   1. is a probability measure;
--   2. is concentrated on $[\underline t, \overline t]$;
--   3. gives zero mass to the two endpoints $\underline t$ and $\overline t$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 2 (Model), p. 10

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **An admissible density defines a type distribution with null endpoints**
(arXiv:2602.20087v2, Section 2, p. 10). If `f` is continuous, positive and integrates to one on
`[t̲, t̄]`, the measure with density `f` on `[t̲, t̄]` is a probability measure concentrated on
`[t̲, t̄]` that gives zero mass to the endpoints. -/
theorem density_type_dist (tl th : ℝ) (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f) :
    IsTypeDistribution (Icc tl th) (densityMeasure tl th f) ∧
      densityMeasure tl th f (Icc tl th \ Ioo tl th) = 0 := by sorry

end ScreeningFrontiers
