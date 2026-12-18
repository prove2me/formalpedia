-- Prove2me | Theorems.hex_8f.hex_32.Thm_MeasSmoothPA_lemma_3
-- name    : MeasSmoothPA.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:51:37.448312+00:00
-- url     : https://prove2.me/theorems/8f32c389-0e1a-5453-9a40-105f472b016e
-- title:
--   Lemma 3 — diverging case of Theorem 2: $\operatorname{Tr}\Pi_\sigma^\perp\rho>\varepsilon$ iff $D_2^{\varepsilon,\mathbb M}$, Primal and Dual are infinite
-- statement:
--   **Lemma 3 (Diverging case).** Let $\rho$ be a quantum state, $\sigma\ge0$ and $\varepsilon\in[0,1)$. If $\operatorname{Tr}\Pi_\sigma^\perp\rho>\varepsilon$, then $D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)=\mathrm{Primal}(\rho,\sigma,\varepsilon)=\mathrm{Dual}(\rho,\sigma,\varepsilon)=\infty$. Otherwise, the quantities are all finite.
--
--   **Formalization Note** "Finite" is rendered as $D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\notin\{\pm\infty\}$ and $\mathrm{Primal},\mathrm{Dual}<\infty$ (Primal and Dual are nonnegative).
--
--   Differences from the source:
--   - reading: the lemma does not restate ρ, σ, ε → ρ a quantum state, σ ≥ 0, ε ∈ [0, 1); reason: Lemmas 3-6 are the steps of the proof of Theorem 2 (p. 14: 'The proof of this result will proceed step by step through a series of lemmas'), whose hypotheses these are
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 3, p. 14

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 3** (Diverging case; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 3, p. 14). For a
quantum state `ρ`, an operator `σ ≥ 0` and `ε ∈ [0, 1)`: if `Tr Π_σ^⊥ ρ > ε`, then
`D_2^{ε,𝕄}(ρ‖σ) = Primal(ρ, σ, ε) = Dual(ρ, σ, ε) = ∞`; otherwise the three quantities are all
finite (`D_2^{ε,𝕄}(ρ‖σ)` is a real number, `Primal` and `Dual` are `< ∞`). -/
theorem lemma_3 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (ε < (kerProj σ * ρ).trace.re →
      D2εM ε ρ σ = ⊤ ∧ primal ρ σ ε = ⊤ ∧ dual ρ σ ε = ⊤) ∧
    ((kerProj σ * ρ).trace.re ≤ ε →
      D2εM ε ρ σ ≠ ⊤ ∧ D2εM ε ρ σ ≠ ⊥ ∧ primal ρ σ ε ≠ ⊤ ∧ dual ρ σ ε ≠ ⊤) := by sorry

end MeasSmoothPA
