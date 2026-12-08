-- Prove2me | Theorems.hex_82.hex_2c.Thm_TomamichelThesis_MinMax_proposition_4_4
-- name    : TomamichelThesis.MinMax.proposition_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:54.485197+00:00
-- url     : https://prove2.me/theorems/822cc173-5517-51f7-af66-d18fc9e0a957
-- title:
--   Proposition 4.4 — Lipschitz continuity of $H_{\min}(A|B)$ in the generalized trace distance (corrected: $\operatorname{tr}(\sigma)$ read as $\operatorname{tr}(\tau)$)
-- statement:
--   Let $\rho,\tau\in\mathcal S_\le(\mathcal H_{AB})$ and $\delta:=D(\rho,\tau)$. Then
--   $$\big|H_{\min}(A|B)_\rho-H_{\min}(A|B)_\tau\big|\le\delta\,\frac{d_A\min\{d_A,d_B\}}{\ln2\cdot\min\{\operatorname{tr}(\rho),\operatorname{tr}(\tau)\}},$$
--   with $d_A=\dim\mathcal H_A$, $d_B=\dim\mathcal H_B$.
--
--   Differences from the source:
--   - correction: denominator $\ln 2\cdot\min\{\operatorname{tr}(\rho),\operatorname{tr}(\sigma)\}$ → $\ln 2\cdot\min\{\operatorname{tr}\rho,\operatorname{tr}\tau\}$; reason: typo: no $\sigma$ is in scope in the statement (p. 68, PDF 74); the proof bounds $\log\Phi(\tau)-\log\Phi(\rho)$ by $\delta d_A\min\{d_A,d_B\}/(\ln2\operatorname{tr}\rho)$ and then exchanges $\rho$ and $\tau$, which yields $\min\{\operatorname{tr}\rho,\operatorname{tr}\tau\}$. Excludes nothing
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Proposition 4.4, p. 68

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Proposition 4.4** (corrected: `tr(σ)` read as `tr(τ)`), arXiv:1203.2142v2, p. 68. For
`ρ, τ ∈ S≤(H_AB)` and `δ = D(ρ, τ)`:
`|H_min(A|B)_ρ − H_min(A|B)_τ| ≤ δ · d_A min{d_A, d_B} / (ln 2 · min{tr ρ, tr τ})`. -/
theorem proposition_4_4 (ρ τ : Matrix (a × b) (a × b) ℂ)
    (hρ : IsSubnormalized ρ) (hτ : IsSubnormalized τ) :
    |Hmin ρ - Hmin τ| ≤
      genTraceDist ρ τ * ((Fintype.card a : ℝ) * ((min (Fintype.card a) (Fintype.card b) : ℕ) : ℝ)) /
        (Real.log 2 * min ρ.trace.re τ.trace.re) := by sorry

end TomamichelThesis.MinMax
