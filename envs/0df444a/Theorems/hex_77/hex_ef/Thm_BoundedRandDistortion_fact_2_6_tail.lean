-- Prove2me | Theorems.hex_77.hex_ef.Thm_BoundedRandDistortion_fact_2_6_tail
-- name    : BoundedRandDistortion.fact_2_6_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:42.160876+00:00
-- url     : https://prove2.me/theorems/77effc60-2766-5ab0-9bce-ecf0ccacdd28
-- title:
--   Fact 2.6 — the tail of $d(j,v)-d(i^*,v)$ is $s_{I_t\succ j}$
-- statement:
--   For every biased metric, every candidate $j$ and every $t\ge0$: $\Pr_{v\sim V}[d(j,v)-d(i^*,v)>t]=s_{I_t\succ j}$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Fact 2.6, p. 8 (PDF 10)

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Fact 2.6 (PDF p. 10). For the biased metric induced by `x` and every `t ≥ 0`:
`Pr_{v∼V}[d(j,v) − d(i*,v) > t] = s_{I_t ≻ j}`. -/
theorem fact_2_6_tail {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (j : C) (t : ℝ) (ht : 0 ≤ t) :
    voterFrac V (fun v => t < dB E B j v - dStar E B v) = sSetCand E (lowerSet B t) j := by sorry

end BoundedRandDistortion
