-- Prove2me | Theorems.hex_97.hex_a3.Thm_MeasSmoothPA_lemma_10
-- name    : MeasSmoothPA.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:01.066056+00:00
-- url     : https://prove2.me/theorems/97a30311-5048-5860-84dc-8342305ae251
-- title:
--   Lemma 10 — hybrid bound $D_2^{\varepsilon,\mathbb M}\le(\alpha-1)D_\alpha^{\mathbb M}+(2-\alpha)D_{\max}^{\varepsilon,\mathbb M}$ and its Rényi relaxation (73)
-- statement:
--   **Lemma 10.** For any $\varepsilon\in(0,1)$ and any $\alpha\in(1,2]$ (with $\rho$ a quantum state and $\sigma\ge0$),
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\le(\alpha-1)D_\alpha^{\mathbb M}(\rho\|\sigma)+(2-\alpha)D_{\max}^{\varepsilon,\mathbb M}(\rho\|\sigma)\le D_\alpha^{\mathbb M}(\rho\|\sigma)+\frac{2-\alpha}{\alpha-1}\log\frac1\varepsilon-(2-\alpha)\log\frac1{1-\varepsilon}.\tag{73}$$
--
--   **Formalization Note** Both inequalities, in `EReal`; real coefficients are coerced to `EReal`.
--
--   Differences from the source:
--   - reading: Lemmas 10 and 11 do not say what ρ and σ are → ρ a quantum state and σ ≥ 0; reason: the lemmas follow Lemma 9 ('any quantum states ρ and σ') and are applied with σ = 𝟙_X ⊗ σ_E in the proof of Theorem 16 (p. 31); this is the planned reading (BRIEF.json pitfalls)
--   - encoding: (2 − α) D_max^{ε,𝕄} at α = 2 → EReal product, 0 · (±∞) = 0; reason: at α = 2 the printed term is absent (coefficient 0); D_max^{ε,𝕄} = ∞ only when D_2^{ε,𝕄} = ∞ = D_2^𝕄, so no instance changes
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 10, p. 21

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 10** (Regula–Tomamichel, arXiv:2603.04493v5, Lemma 10, p. 21). For a quantum state `ρ`,
an operator `σ ≥ 0`, `ε ∈ (0, 1)` and `α ∈ (1, 2]` (73):
`D_2^{ε,𝕄}(ρ‖σ) ≤ (α - 1) D_α^𝕄(ρ‖σ) + (2 - α) D_max^{ε,𝕄}(ρ‖σ)
  ≤ D_α^𝕄(ρ‖σ) + (2-α)/(α-1) log 1/ε - (2 - α) log 1/(1-ε)`.
All quantities in `EReal` (`0 · ∞ = 0` at `α = 2`); `log` natural. -/
theorem lemma_10 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε α : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    D2εM ε ρ σ ≤ ((α - 1 : ℝ) : EReal) * DαM α ρ σ + ((2 - α : ℝ) : EReal) * DmaxεM ε ρ σ ∧
    ((α - 1 : ℝ) : EReal) * DαM α ρ σ + ((2 - α : ℝ) : EReal) * DmaxεM ε ρ σ ≤
      DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) -
        (2 - α) * Real.log (1 / (1 - ε)) : ℝ) : EReal) := by sorry

end MeasSmoothPA
