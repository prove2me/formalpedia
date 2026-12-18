-- Prove2me | Theorems.hex_a4.hex_2c.Thm_MeasSmoothPA_lemma_11
-- name    : MeasSmoothPA.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:42.598398+00:00
-- url     : https://prove2.me/theorems/a42cb710-a0b5-55c5-8b6b-5bdde8d8587b
-- title:
--   Lemma 11 — $D_2^{\varepsilon,\mathbb M}\le D_\alpha^{\mathbb M}+\frac{2-\alpha}{\alpha-1}\log\frac1\varepsilon-\frac\alpha{\alpha-1}h(\frac{2-\alpha}\alpha)$ and its closed form (78)
-- statement:
--   **Lemma 11** ([Gou26, Theorem 1]). For all $\varepsilon\in(0,1)$ and all $\alpha\in(1,2]$ (with $\rho$ a quantum state and $\sigma\ge0$),
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\le D_\alpha^{\mathbb M}(\rho\|\sigma)+\frac{2-\alpha}{\alpha-1}\log\frac1\varepsilon-\frac\alpha{\alpha-1}h\Big(\frac{2-\alpha}\alpha\Big)=D_\alpha^{\mathbb M}(\rho\|\sigma)+\frac{2-\alpha}{\alpha-1}\log\frac1\varepsilon+\frac{2-\alpha}{\alpha-1}\log\frac{2-\alpha}\alpha+2\log\frac{2(\alpha-1)}\alpha,\tag{78}$$
--   where $h(a)=-a\log a-(1-a)\log(1-a)$ is the binary entropy.
--
--   **Formalization Note** The inequality and the closed-form identity are two conjuncts in `EReal`. At $\alpha=2$, $h(0)$ and $0\cdot\log0$ are evaluated with `Real.log 0 = 0`, i.e. $0\log0=0$.
--
--   Differences from the source:
--   - reading: Lemmas 10 and 11 do not say what ρ and σ are → ρ a quantum state and σ ≥ 0; reason: the lemmas follow Lemma 9 ('any quantum states ρ and σ') and are applied with σ = 𝟙_X ⊗ σ_E in the proof of Theorem 16 (p. 31); this is the planned reading (BRIEF.json pitfalls)
--   - encoding: 0 · log 0 in h(0) and in (2−α)/(α−1) log((2−α)/α) at α = 2 → Real.log 0 = 0, so the terms are 0; reason: the standard convention h(0) = 0, 0 log 0 = 0 the binary entropy uses
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 11, p. 22

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 11** ([Gou26, Theorem 1]; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 11, p. 22). For a
quantum state `ρ`, an operator `σ ≥ 0`, `ε ∈ (0, 1)` and `α ∈ (1, 2]` (78):
`D_2^{ε,𝕄}(ρ‖σ) ≤ D_α^𝕄(ρ‖σ) + (2-α)/(α-1) log 1/ε - α/(α-1) h((2-α)/α)
  = D_α^𝕄(ρ‖σ) + (2-α)/(α-1) log 1/ε + (2-α)/(α-1) log (2-α)/α + 2 log 2(α-1)/α`,
with `h(a) = -a log a - (1 - a) log(1 - a)` the binary entropy (natural `log`, `0 log 0 = 0`, which
`Real.log 0 = 0` gives at `α = 2`). -/
theorem lemma_11 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε α : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    let h : ℝ → ℝ := fun a => -a * Real.log a - (1 - a) * Real.log (1 - a)
    D2εM ε ρ σ ≤ DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) -
        α / (α - 1) * h ((2 - α) / α) : ℝ) : EReal) ∧
    DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) -
        α / (α - 1) * h ((2 - α) / α) : ℝ) : EReal) =
      DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) +
        (2 - α) / (α - 1) * Real.log ((2 - α) / α) +
        2 * Real.log (2 * (α - 1) / α) : ℝ) : EReal) := by sorry

end MeasSmoothPA
