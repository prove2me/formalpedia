-- Prove2me | Theorems.hex_93.hex_07.Thm_InflMaxAdapt_arcValue_le_arcDP
-- name    : InflMaxAdapt.arcValue_le_arcDP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:51.715584+00:00
-- url     : https://prove2.me/theorems/9307c7a8-e78d-5372-98d9-02e09556931e
-- title:
--   Adaptive policies are bounded by the dynamic program (arc model)
-- statement:
--   Let $V$ be finite, $p:V\times V\to[0,1]$, and let $\pi$ be an adaptive policy with budget $k$ in the arc model: an external random variable $\omega\sim\mu$ (independent of the live arcs, with measurable decision rules) and rules choosing the $i$-th seed $v_i$ from $\omega$ and the cascades $C(v_1),\dots,C(v_{i-1})$ of the earlier seeds. Then
--   $$\mathbb E\big[|C(\{v_1,\dots,v_k\})|\big]\le \mathrm{DP}^{\mathrm{arc}}_k(\emptyset),$$
--   where $\mathrm{DP}^{\mathrm{arc}}$ is the dynamic program over active sets (definition `InflMaxAdapt_DP`).
--
--   The reason is a Markov property of the exploration: after $i$ seeds with active set $W_i$, everything the policy has observed is a function of the arcs whose tail lies in $W_i$, while the future new activations only use arcs with both endpoints outside $W_i$, which are still fresh. This is one half of the dynamic-programming description of the adaptive value used for footnote 3 of the source.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_98.hex_33.Def_InflMaxAdapt_arcValue
import Definitions.hex_7a.hex_e8.Def_InflMaxAdapt_Policy_IsMeasurable

open MeasureTheory

namespace InflMaxAdapt

/-- Every measurable adaptive policy with budget `k` in the arc model has expected influence at
most the dynamic-programming value `arcDP p k ∅`. -/
theorem arcValue_le_arcDP {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (π : Policy V k Ω) (hπ : π.IsMeasurable) :
    arcValue p μ π ≤ arcDP p k ∅ := by sorry

end InflMaxAdapt
