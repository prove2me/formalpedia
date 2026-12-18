-- Prove2me | Theorems.hex_5f.hex_a3.Thm_WernerNondistill_eq_7
-- name    : WernerNondistill.eq_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:57.290626+00:00
-- url     : https://prove2.me/theorems/5fa36680-0d15-5e53-ae9e-d5aff969c9e7
-- title:
--   Eq. (7) — $\gamma_2=\frac12$, $\gamma_3=\frac16$, $\gamma_4\approx0.1241036$, $\gamma_5\approx0.0981112$, $k\gamma_k\to\mathrm{arsinh}\frac12=\log\frac{1+\sqrt5}2$
-- statement:
--   $\gamma_2=\frac12$, $\gamma_3=\frac16$, $|\gamma_4-0.1241036|\le5\cdot10^{-8}$, $|\gamma_5-0.0981112|\le5\cdot10^{-8}$, and $k\gamma_k\to\mathrm{arsinh}(\frac12)=\log\frac{1+\sqrt5}2$.
--
--   Differences from the source:
--   - reading: γ4 ≈ 0.1241036, γ5 ≈ 0.0981112 → within half a unit of the last printed digit, 5·10⁻⁸; reason: rounded decimals; the true values 0.12410359970 and 0.09811120089 satisfy it
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Eq. (7) (first values of γ_k), p. 3

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Eq. (7), p. 3: "The first values are `γ2 = 1/2`, `γ3 = 1/6`, `γ4 ≈ 0.1241036`,
`γ5 ≈ 0.0981112`, and `k γ_k → arsinh(1/2) = log((1 + √5)/2)` (7)."

`≈` with seven printed decimals: within half a unit of the last printed digit (`5·10⁻⁸`).
-/

open Matrix
open Filter Topology

namespace WernerNondistill

/-- **Eq. (7).** `γ₂ = 1/2`, `γ₃ = 1/6`, `γ₄ ≈ 0.1241036`, `γ₅ ≈ 0.0981112` (within `5·10⁻⁸`), and
`k γ_k → arsinh(1/2) = log((1 + √5)/2)`. -/
theorem eq_7 :
    gamma 2 = 1 / 2 ∧ gamma 3 = 1 / 6 ∧
      |gamma 4 - 0.1241036| ≤ 5 / 10 ^ 8 ∧ |gamma 5 - 0.0981112| ≤ 5 / 10 ^ 8 ∧
      Tendsto (fun k : ℕ => (k : ℝ) * gamma k) atTop (𝓝 (Real.arsinh (1 / 2))) ∧
      Real.arsinh (1 / 2) = Real.log ((1 + Real.sqrt 5) / 2) := by sorry

end WernerNondistill
