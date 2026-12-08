-- Prove2me | Theorems.hex_8c.hex_3f.Thm_TomamichelThesis_MinMax_proposition_4_3
-- name    : TomamichelThesis.MinMax.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:49.948272+00:00
-- url     : https://prove2.me/theorems/8c3f0cee-d693-580f-8fbd-4f4143101213
-- title:
--   Proposition 4.3 — $-\log\min\{d^*_A,d^*_B\}\le H_{\min}(A|B)_\rho-\log t\le t\,H(A|B)_\rho\le H_{\max}(A|B)_\rho+\log t\le\log\min\{d^*_A,d^*_{AB}\}$
-- statement:
--   Let $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$, $d^*_A=\operatorname{rank}\rho_A$, $d^*_B=\operatorname{rank}\rho_B$ and $d^*_{AB}=\operatorname{rank}\rho_{AB}$. Then, using $t=1/\operatorname{tr}(\rho)$, the following bounds hold:
--   $$-\log\min\{d^*_A,d^*_B\}\le H_{\min}(A|B)_\rho-\log t\le t\,H(A|B)_\rho\le H_{\max}(A|B)_\rho+\log t\le\log\min\{d^*_A,d^*_{AB}\}.$$
--   All four inequalities are stated; logarithms are binary and $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$ is not renormalized.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
--   - encoding: $H_{\max}(A|B)_\rho=\max_\sigma\log\|\sqrt{\rho_{AB}}\sqrt{1_A\otimes\sigma_B}\|_1^2$ → `Hmax ρ` = $\log$ of the supremum of $\|\sqrt{\rho}\sqrt{1\otimes\sigma}\|_1^2$ over $\sigma\in\mathcal S_\le(\mathcal H_B)$; reason: $\log$ is increasing and the supremum is positive for $\rho\ne0$, so the two agree; writing $\log$ outside avoids Lean's $\log 0=0$ at a $\sigma$ orthogonal to $\rho_B$
--   - encoding: $H_{\min}(A|B)_\rho=\max_\sigma\sup\{\lambda\}$ → one real supremum over the pairs $(\sigma,\lambda)$; reason: the max of the sups is the sup over the union; nonempty and bounded above for $\operatorname{tr}\rho>0$
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Proposition 4.3, p. 67

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Proposition 4.3**, arXiv:1203.2142v2, p. 67. Let `ρ_AB ∈ S≤(H_AB)`, `d*_A = rank ρ_A`,
`d*_B = rank ρ_B`, `d*_AB = rank ρ_AB` and `t = 1/tr ρ`. Then
`−log min{d*_A, d*_B} ≤ H_min(A|B)_ρ − log t ≤ t H(A|B)_ρ ≤ H_max(A|B)_ρ + log t
  ≤ log min{d*_A, d*_AB}`. -/
theorem proposition_4_3 (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsSubnormalized ρ) :
    let t : ℝ := 1 / ρ.trace.re
    let dA : ℕ := (WildeQIT.partialTraceRight ρ).rank
    let dB : ℕ := (WildeQIT.partialTraceLeft ρ).rank
    let dAB : ℕ := ρ.rank
    (-Real.logb 2 ((min dA dB : ℕ) : ℝ) ≤ Hmin ρ - Real.logb 2 t) ∧
    Hmin ρ - Real.logb 2 t ≤ t * condEntropy ρ ∧
    t * condEntropy ρ ≤ Hmax ρ + Real.logb 2 t ∧
    Hmax ρ + Real.logb 2 t ≤ Real.logb 2 ((min dA dAB : ℕ) : ℝ) := by sorry

end TomamichelThesis.MinMax
