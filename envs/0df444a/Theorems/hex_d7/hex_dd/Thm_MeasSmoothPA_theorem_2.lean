-- Prove2me | Theorems.hex_d7.hex_dd.Thm_MeasSmoothPA_theorem_2
-- name    : MeasSmoothPA.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:52:43.687746+00:00
-- url     : https://prove2.me/theorems/d7dd5ecc-967e-5eb0-b85e-70c1d911990e
-- title:
--   Theorem 2 (goal) — variational form of the measured smooth collision divergence: Hermitian smoothing (38), dual form (39), finiteness criterion and attainment
-- statement:
--   **Theorem 2.** For all quantum states $\rho$, all operators $\sigma\ge0$, and all $\varepsilon\in[0,1)$,
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)=\log\inf\{\|R\|_\sigma^2\mid R=R^\dagger,\ \|\rho-R\|_+\le\varepsilon,\ R\le\rho\}\tag{38}$$
--   $$=\log\sup_{0\le W\le\mathbb 1}\frac{(\operatorname{Tr}(W\rho)-\varepsilon)_+^2}{\operatorname{Tr}W^2\sigma},\tag{39}$$
--   where $(x)_+=\max\{0,x\}$, $a/0=\infty$ for $a>0$ and $0/0=0$. Furthermore, $D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)<\infty$ if and only if $\operatorname{Tr}\Pi_\sigma^\perp\rho\le\varepsilon$, where $\Pi_\sigma^\perp$ is the projection onto the kernel of $\sigma$. Whenever this is the case, there exists an optimal solution $R$ achieving the infimum in (38).
--
--   **Formalization Note** $D_2^{\varepsilon,\mathbb M}$ is defined by Definition 1 (37) (measurements, then classical trace smoothing), not by (38). The infimum (38) and supremum (39) are `primal` and `dual` in $[0,\infty]$ and $\log:[0,\infty]\to[-\infty,\infty]$. Attainment is the existence of a feasible $R$ with $\|R\|_\sigma^2=\mathrm{Primal}$.
--
--   Differences from the source:
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
--   - encoding: a/0 = ∞ for a > 0 and 0/0 = 0 in (39) → division in ℝ≥0∞; reason: ℝ≥0∞ division has exactly these values
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Theorem 2, p. 14

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Theorem 2** (Variational form of the measured smooth collision divergence; Regula–Tomamichel,
arXiv:2603.04493v5, Theorem 2, p. 14). For every quantum state `ρ`, every operator `σ ≥ 0` and every
`ε ∈ [0, 1)`:

* (38) `D_2^{ε,𝕄}(ρ‖σ) = log inf{‖R‖_σ² | R = R†, ‖ρ - R‖₊ ≤ ε, R ≤ ρ}`;
* (39) `D_2^{ε,𝕄}(ρ‖σ) = log sup_{0 ≤ W ≤ 𝟙} (Tr(Wρ) - ε)₊² / Tr W²σ`, with `a/0 = ∞` for `a > 0`
  and `0/0 = 0`;
* `D_2^{ε,𝕄}(ρ‖σ) < ∞` if and only if `Tr Π_σ^⊥ ρ ≤ ε`;
* whenever `Tr Π_σ^⊥ ρ ≤ ε`, some feasible `R` achieves the infimum in (38).

`log` is natural, `log ∞ = ∞`, `log 0 = -∞`. -/
theorem theorem_2 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    D2εM ε ρ σ = ENNReal.log (primal ρ σ ε) ∧
    D2εM ε ρ σ = ENNReal.log (dual ρ σ ε) ∧
    (D2εM ε ρ σ < ⊤ ↔ (kerProj σ * ρ).trace.re ≤ ε) ∧
    ((kerProj σ * ρ).trace.re ≤ ε →
      ∃ R : Matrix d d ℂ, PrimalFeasible ρ ε R ∧ buresSq σ R = primal ρ σ ε) := by sorry

end MeasSmoothPA
