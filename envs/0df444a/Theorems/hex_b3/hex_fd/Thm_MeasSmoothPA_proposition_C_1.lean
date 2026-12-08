-- Prove2me | Theorems.hex_b3.hex_fd.Thm_MeasSmoothPA_proposition_C_1
-- name    : MeasSmoothPA.proposition_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:25.359017+00:00
-- url     : https://prove2.me/theorems/b3fdaaf9-efd6-5b4f-935e-1fafe293e1dc
-- title:
--   Proposition C.1 — $\exp(-H_{\min}^{\varepsilon,\mathbb M,\uparrow}(X|E))=\sup_{t\in[0,1]}[p'_{\rm guess}(X|E,t)-\varepsilon t]$ (C7)
-- statement:
--   **Proposition C.1.** For any CQ state $\rho_{XE}$ and any $\varepsilon\in[0,1)$, the measured smooth min-entropy can be expressed as
--   $$\exp\big(-H_{\min}^{\varepsilon,\mathbb M,\uparrow}(X|E)_\rho\big)=\sup_{t\in[0,1]}\big[p'_{\rm guess}(X|E,t)_\rho-\varepsilon t\big].\tag{C7}$$
--
--   **Formalization Note** Both sides are in $[0,\infty]$; the bracket is computed with truncation at $0$.
--
--   Differences from the source:
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - encoding: sup over t ∈ [0,1] of the real number p'_guess(X|E,t) − εt → ⨆ over t ∈ [0,1] in ℝ≥0∞ of p'_guess(X|E,t) − ofReal(εt) (truncated subtraction); reason: at t = 0 the bracket is 0 (p'_guess(X|E,0) = 0), so truncating negative brackets at 0 does not change the supremum
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Proposition C.1, p. 52

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Proposition C.1** (Regula–Tomamichel, arXiv:2603.04493v5, Proposition C.1, p. 52). For any
classical–quantum state `ρ_XE` and any `ε ∈ [0, 1)` (C7):
`exp(-H_min^{ε,𝕄,↑}(X|E)_ρ) = sup_{t ∈ [0,1]} [p'_guess(X|E, t)_ρ - εt]`,
with `p'_guess` the parametrised guessing probability (C6). The bracket is computed in `[0, ∞]`
(truncated at `0`); the value `0` at `t = 0` is attained, so the supremum is unchanged. -/
theorem proposition_C_1 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    EReal.exp (- HminεMup ε (cqOp ρ)) =
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, (pGuess' ρ t - ENNReal.ofReal (ε * t)) := by sorry

end MeasSmoothPA
