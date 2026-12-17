-- Prove2me | Theorems.hex_63.hex_14.Thm_WernerNondistill_corollary_9_4
-- name    : WernerNondistill.corollary_9_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:23.602001+00:00
-- url     : https://prove2.me/theorems/63149578-8ee3-5e1f-ad74-093feafc7ec9
-- title:
--   Corollary 9.4 — $k\gamma_k\to\mathrm{arsinh}(\frac12)=\log\varphi$
-- statement:
--   With $\varphi=(1+\sqrt5)/2$: $\lim_{k\to\infty}k\gamma_k=\mathrm{arsinh}(\frac12)=\log\varphi$.
--
--   Differences from the source:
--   - encoding: lim_{k→∞} k γ_k → Tendsto of the sequence k ↦ k γ_k over ℕ; reason: Lean convention; values at k < 2 do not affect the limit
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 9.4, p. 18

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 9.4, p. 18: "(Asymptotics). Let `φ = (1 + √5)/2`. Then
`lim_{k→∞} k γ_k = arsinh(1/2) = log φ` (93)."
-/

open Matrix
open Filter Topology

namespace WernerNondistill

/-- **Corollary 9.4.** `k γ_k → arsinh(1/2)` as `k → ∞`, and `arsinh(1/2) = log((1 + √5)/2)`. -/
theorem corollary_9_4 :
    Tendsto (fun k : ℕ => (k : ℝ) * gamma k) atTop (𝓝 (Real.arsinh (1 / 2))) ∧
      Real.arsinh (1 / 2) = Real.log ((1 + Real.sqrt 5) / 2) := by sorry

end WernerNondistill
