-- Prove2me | Theorems.hex_c2.hex_bf.Thm_MeasSmoothPA_proposition_21
-- name    : MeasSmoothPA.proposition_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:10.841625+00:00
-- url     : https://prove2.me/theorems/c2bfcfee-0cc8-5c99-a3aa-08651c0cc15f
-- title:
--   Proposition 21 (goal) — one-shot converse for every hash function, (142) and (143)
-- statement:
--   **Proposition 21.** For any CQ state $\rho_{XE}$, any $\varepsilon\in(0,1)$, and any $\delta\in(0,1-\varepsilon)$,
--   $$\ell_\varepsilon(\rho_{XE})\le H_{\min}^{\sqrt\varepsilon,P,\downarrow}(X|E)_\rho+\log\frac1{1-\varepsilon}\le H_{\min}^{\varepsilon+\delta,\mathbb M,\downarrow}(X|E)_\rho+\log\frac{\varepsilon+\delta}\delta.\tag{142}$$
--   For the choice $\delta=(k-1)\varepsilon$ with any $k\in(1,1/\varepsilon)$ this gives in particular
--   $$\ell_\varepsilon(\rho_{XE})\le H_{\min}^{k\varepsilon,\mathbb M,\downarrow}(X|E)_\rho+\log\frac k{k-1}.\tag{143}$$
--
--   **Formalization Note** For fixed $\rho_{XE}$ and $\varepsilon$, the conclusion is (142) for every $\delta\in(0,1-\varepsilon)$ and (143) for every $k\in(1,1/\varepsilon)$, in `EReal`.
--
--   Differences from the source:
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - encoding: ℓ_ε(ρ_XE) = max{log |Z| | 𝔼_f ‖ρ^f_ZE − 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε} (22) → extractable ε ρ: supremum in EReal of log m over sizes m ≥ 1 with a feasible distribution on functions X → Fin m; reason: for ε < 1 the feasible sizes are bounded and include m = 1, so the supremum is the paper's maximum
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Proposition 21, p. 36

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Proposition 21** (One-shot converse; Regula–Tomamichel, arXiv:2603.04493v5, Proposition 21,
p. 36). For any classical–quantum state `ρ_XE` and any `ε ∈ (0, 1)`:

(142) for any `δ ∈ (0, 1 - ε)`,
`ℓ_ε(ρ_XE) ≤ H_min^{√ε,P,↓}(X|E)_ρ + log 1/(1-ε) ≤ H_min^{ε+δ,𝕄,↓}(X|E)_ρ + log (ε+δ)/δ`;

(143) for any `k ∈ (1, 1/ε)`, `ℓ_ε(ρ_XE) ≤ H_min^{kε,𝕄,↓}(X|E)_ρ + log k/(k-1)`. -/
theorem proposition_21 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ δ : ℝ, 0 < δ → δ < 1 - ε →
      extractable ε ρ ≤
          HminPdown (Real.sqrt ε) (cqOp ρ) + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ∧
      HminPdown (Real.sqrt ε) (cqOp ρ) + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ≤
          HminεMdown (ε + δ) (cqOp ρ) + ((Real.log ((ε + δ) / δ) : ℝ) : EReal)) ∧
    (∀ k : ℝ, 1 < k → k < 1 / ε →
      extractable ε ρ ≤ HminεMdown (k * ε) (cqOp ρ) + ((Real.log (k / (k - 1)) : ℝ) : EReal)) := by sorry

end MeasSmoothPA
