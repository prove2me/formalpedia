-- Prove2me | Theorems.hex_d3.hex_22.Thm_InflMaxAdapt_arcDP_le_Adaptive
-- name    : InflMaxAdapt.arcDP_le_Adaptive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:51.790937+00:00
-- url     : https://prove2.me/theorems/d322cefd-43a2-500a-9a72-b90e14d1f391
-- title:
--   The dynamic program is attained by an adaptive policy (arc model)
-- statement:
--   Let $V$ be finite and $p:V\times V\to[0,1]$. For every budget $k$,
--   $$\mathrm{DP}^{\mathrm{arc}}_k(\emptyset)\le \mathrm{Adaptive}_k(V,p).$$
--
--   The policy attaining the dynamic program is deterministic: at each step it computes the active set $W$ (the union of the observed cascades) and probes a vertex maximizing $v\mapsto\mathbb E[\mathrm{DP}_{m}(W\cup\mathrm{New}(W,v))]$, where $m$ is the number of probes left after this one. Together with the reverse inequality this identifies the adaptive value with the dynamic program, as used for footnote 3 of the source.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_80.hex_13.Def_InflMaxAdapt_Adaptive

namespace InflMaxAdapt

/-- The dynamic-programming value is attained by an adaptive policy in the arc model, so it is
at most `Adaptive_k`. -/
theorem arcDP_le_Adaptive {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    arcDP p k ∅ ≤ Adaptive p k := by sorry

end InflMaxAdapt
