-- Prove2me | Theorems.hex_66.hex_dc.Thm_MeasSmoothPA_theorem_14
-- name    : MeasSmoothPA.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:02.296607+00:00
-- url     : https://prove2.me/theorems/66dc3385-ac56-5f75-b849-cf4f9f8f4430
-- title:
--   Theorem 14 (main goal) — tightened smoothed leftover hash lemma: both inequalities of (96) and both of (97)
-- statement:
--   **Theorem 14.** For any classical–quantum state $\rho_{XE}$, any state $\sigma_E$, any $\varepsilon\in[0,1)$, and any 2*-universal family of hash functions $f:\mathcal X\to\mathcal Z$,
--   $$\mathbb E_f\frac12\Big\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\Big\|_1\le\varepsilon+\frac12\sqrt{(|\mathcal Z|-1)\,Q_2^{\varepsilon,\mathbb M}(\rho_{XE}\|\mathbb 1_X\otimes\sigma_E)}\le\varepsilon+\frac12\sqrt{(|\mathcal Z|-1)(1-\varepsilon)\,Q_{\max}^{\varepsilon,\mathbb M}(\rho_{XE}\|\mathbb 1_X\otimes\sigma_E)}.\tag{96}$$
--   As a result, for any $\varepsilon\in(0,1)$ and any $\mu\in(0,\varepsilon)$ there exists a randomness extraction protocol such that
--   $$\ell_\varepsilon(\rho_{XE})\ge H_2^{\varepsilon-\mu,\mathbb M,\uparrow}(X|E)_\rho-\log\frac1{4\mu^2}\ge H_{\min}^{\varepsilon-\mu,\mathbb M,\uparrow}(X|E)_\rho-\log\frac{1-\varepsilon+\mu}{4\mu^2}.\tag{97}$$
--
--   **Formalization Note** The statement is a conjunction: (96) for every $\sigma_E$, $\varepsilon\in[0,1)$, finite nonempty $\mathcal Z$ and 2*-universal family, and (97) for every $\varepsilon\in(0,1)$, $\mu\in(0,\varepsilon)$. The right sides of (96) are in $[0,\infty]$ with $\sqrt{\cdot}=(\cdot)^{1/2}$. $\ell_\varepsilon$ and the entropies are in `EReal`.
--
--   Differences from the source:
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - encoding: a family F of hash functions f : X → Z with a distribution μ_F; 𝔼_f the expectation; |Z| ≥ 1 → HashFamily X Z: a probability vector on all functions X → Z, 𝔼_f g = Σ_f w(f) g(f); Z any finite nonempty type; reason: expectations only depend on the induced distribution on functions (p. 9), and every distribution on functions is induced by a family
--   - encoding: output alphabet Z with |Z| elements → Z : Type with [Fintype Z] [Nonempty Z] (theorem quantifies over all such Z); reason: Lean convention for a finite set of size |Z| ≥ 1
--   - encoding: real-valued expected error compared with a bound that may be +∞ → ENNReal.ofReal of the expected error ≤ a bound in ℝ≥0∞ (0·∞ = 0 only at |Z| = 1, where the left side is 0); reason: avoids truncation of +∞; at |Z| = 1 the left side is 0, so the convention changes no instance
--   - reading: 'there exists a randomness extraction protocol such that ℓ_ε(ρ_XE) ≥ …' → the inequality on ℓ_ε(ρ_XE); reason: ℓ_ε is itself the maximum over protocols (22), so the existence clause is the inequality
--   - encoding: ℓ_ε(ρ_XE) = max{log |Z| | 𝔼_f ‖ρ^f_ZE − 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε} (22) → extractable ε ρ: supremum in EReal of log m over sizes m ≥ 1 with a feasible distribution on functions X → Fin m; reason: for ε < 1 the feasible sizes are bounded and include m = 1, so the supremum is the paper's maximum
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Theorem 14, p. 27

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Theorem 14** (Tightened smoothed leftover hash lemma; Regula–Tomamichel, arXiv:2603.04493v5,
Theorem 14, p. 27). Let `ρ_XE` be a classical–quantum state (blocks `ρ x = p_X(x) ρ_{E,x}`).

(96) For any state `σ_E`, any `ε ∈ [0, 1)` and any 2*-universal family of hash functions
`f : X → Z` (`|Z| ≥ 1`),
`𝔼_f ½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁ ≤ ε + ½ √((|Z| - 1) Q_2^{ε,𝕄}(ρ_XE‖𝟙_X ⊗ σ_E))
  ≤ ε + ½ √((|Z| - 1)(1 - ε) Q_max^{ε,𝕄}(ρ_XE‖𝟙_X ⊗ σ_E))`.

(97) For any `ε ∈ (0, 1)` and `μ ∈ (0, ε)`,
`ℓ_ε(ρ_XE) ≥ H_2^{ε-μ,𝕄,↑}(X|E)_ρ - log 1/(4μ²) ≥ H_min^{ε-μ,𝕄,↑}(X|E)_ρ - log (1-ε+μ)/(4μ²)`
(the paper's "there exists a randomness extraction protocol such that …": `ℓ_ε` is itself the
maximum over protocols, Eq. (22)).

The right-hand sides of (96) are in `[0, ∞]`; `log` natural. -/
theorem theorem_14 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) :
    (∀ (σ : Matrix E E ℂ), IsState σ → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] [Nonempty Z] (F : HashFamily X Z),
        F.IsTwoStarUniversal →
        ENNReal.ofReal (F.expect fun f => hashErr f ρ) ≤
            ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
              (((Fintype.card Z : ℝ≥0∞) - 1) *
                Q2εM ε (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ) ∧
        ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
              (((Fintype.card Z : ℝ≥0∞) - 1) *
                Q2εM ε (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
              (((Fintype.card Z : ℝ≥0∞) - 1) * ENNReal.ofReal (1 - ε) *
                QmaxεM ε (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ)) ∧
    (∀ ε μ : ℝ, 0 < ε → ε < 1 → 0 < μ → μ < ε →
      H2εMup (ε - μ) (cqOp ρ) - ((Real.log (1 / (4 * μ ^ 2)) : ℝ) : EReal) ≤ extractable ε ρ ∧
      HminεMup (ε - μ) (cqOp ρ) - ((Real.log ((1 - ε + μ) / (4 * μ ^ 2)) : ℝ) : EReal) ≤
        H2εMup (ε - μ) (cqOp ρ) - ((Real.log (1 / (4 * μ ^ 2)) : ℝ) : EReal)) := by sorry

end MeasSmoothPA
