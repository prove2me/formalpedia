-- Prove2me | Theorems.hex_c4.hex_cc.Thm_InflMaxAdapt_edgeDP_le_edgeAdaptive
-- name    : InflMaxAdapt.edgeDP_le_edgeAdaptive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:51.886484+00:00
-- url     : https://prove2.me/theorems/c4cc0af4-bfda-5eda-a4a2-c97909beba88
-- title:
--   The dynamic program is attained by an adaptive policy (edge model)
-- statement:
--   Let $V$ be finite and $q$ edge probabilities in $[0,1]$. For every budget $k$,
--   $$\mathrm{DP}^{\mathrm{edge}}_k(\emptyset)\le \mathrm{Adaptive}^{\mathrm{edge}}_k(V,q),$$
--   the adaptive value in the undirected-edge model. The attaining policy is the deterministic greedy policy with respect to the dynamic program. Used for footnote 3 of the source.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_0f.hex_4c.Def_InflMaxAdapt_edgeAdaptive

namespace InflMaxAdapt

/-- The dynamic-programming value is attained by an adaptive policy in the undirected-edge
model, so it is at most `Adaptive_k` there. -/
theorem edgeDP_le_edgeAdaptive {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k : ℕ) :
    edgeDP q k ∅ ≤ edgeAdaptive q k := by sorry

end InflMaxAdapt
