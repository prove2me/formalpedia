-- Prove2me | Theorems.hex_53.hex_9d.Thm_MeasSmoothPA_corollary_15
-- name    : MeasSmoothPA.corollary_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:30.919208+00:00
-- url     : https://prove2.me/theorems/539dcfa8-726a-5796-9cad-acafa9b327dd
-- title:
--   Corollary 15 — purified-distance form of the leftover hash lemma (103) and $\ell_\varepsilon\ge H_{\min}^{\sqrt{\varepsilon-\mu},P,\uparrow}-\log\frac1{4\mu^3}$ (104)
-- statement:
--   **Corollary 15.** Let $\rho_{XE}$ be a classical–quantum state. For all $\varepsilon\in(0,1)$ and any 2*-universal family of hash functions,
--   $$\mathbb E_f\frac12\Big\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\Big\|_1\le\varepsilon+\Big[\frac{|\mathcal Z|-1}4\exp\big(-H_{\min}^{\sqrt\varepsilon,P,\uparrow}(X|E)_\rho\big)\Big]^{1/3}.\tag{103}$$
--   Accordingly, for all $\varepsilon\in(0,1)$ and all $\mu\in(0,\varepsilon)$, there exists a randomness extraction protocol such that
--   $$\ell_\varepsilon(\rho_{XE})\ge H_{\min}^{\sqrt{\varepsilon-\mu},P,\uparrow}(X|E)_\rho-\log\frac1{4\mu^3}.\tag{104}$$
--
--   **Formalization Note** Conjunction of (103) and (104). The purified distance is $P(\rho,\rho')=\sqrt{1-\|\sqrt\rho\sqrt{\rho'}\|_1^2}$ with $\operatorname{Tr}\rho=1$, $\operatorname{Tr}\rho'\le1$ (15).
--
--   Differences from the source:
--   - reading: the statement does not name ρ_XE → any CQ state ρ_XE (hypothesis IsCQState ρ); reason: Sections IV-V concern a CQ state ρ_XE throughout (p. 9), as Theorem 14 and Proposition 21 state explicitly
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - encoding: a family F of hash functions f : X → Z with a distribution μ_F; 𝔼_f the expectation; |Z| ≥ 1 → HashFamily X Z: a probability vector on all functions X → Z, 𝔼_f g = Σ_f w(f) g(f); Z any finite nonempty type; reason: expectations only depend on the induced distribution on functions (p. 9), and every distribution on functions is induced by a family
--   - encoding: output alphabet Z with |Z| elements → Z : Type with [Fintype Z] [Nonempty Z] (theorem quantifies over all such Z); reason: Lean convention for a finite set of size |Z| ≥ 1
--   - encoding: real-valued expected error compared with a bound that may be +∞ → ENNReal.ofReal of the expected error ≤ a bound in ℝ≥0∞ (0·∞ = 0 only at |Z| = 1, where the left side is 0); reason: avoids truncation of +∞; at |Z| = 1 the left side is 0, so the convention changes no instance
--   - reading: 'there exists a randomness extraction protocol such that ℓ_ε(ρ_XE) ≥ …' → the inequality on ℓ_ε(ρ_XE); reason: ℓ_ε is itself the maximum over protocols (22), so the existence clause is the inequality
--   - encoding: ℓ_ε(ρ_XE) = max{log |Z| | 𝔼_f ‖ρ^f_ZE − 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε} (22) → extractable ε ρ: supremum in EReal of log m over sizes m ≥ 1 with a feasible distribution on functions X → Fin m; reason: for ε < 1 the feasible sizes are bounded and include m = 1, so the supremum is the paper's maximum
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Corollary 15, p. 28

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Corollary 15** (Regula–Tomamichel, arXiv:2603.04493v5, Corollary 15, p. 28). Let `ρ_XE` be a
classical–quantum state.

(103) For all `ε ∈ (0, 1)` and any 2*-universal family of hash functions `f : X → Z` (`|Z| ≥ 1`),
`𝔼_f ½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁ ≤ ε + [(|Z| - 1)/4 · exp(-H_min^{√ε,P,↑}(X|E)_ρ)]^{1/3}`.

(104) For all `ε ∈ (0, 1)` and all `μ ∈ (0, ε)`,
`ℓ_ε(ρ_XE) ≥ H_min^{√(ε-μ),P,↑}(X|E)_ρ - log 1/(4μ³)`. -/
theorem corollary_15 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] [Nonempty Z] (F : HashFamily X Z),
        F.IsTwoStarUniversal →
        ENNReal.ofReal (F.expect fun f => hashErr f ρ) ≤
          ENNReal.ofReal ε + (((Fintype.card Z : ℝ≥0∞) - 1) / 4 *
            EReal.exp (- HminPup (Real.sqrt ε) (cqOp ρ))) ^ (1 / 3 : ℝ)) ∧
    (∀ ε μ : ℝ, 0 < ε → ε < 1 → 0 < μ → μ < ε →
      HminPup (Real.sqrt (ε - μ)) (cqOp ρ) - ((Real.log (1 / (4 * μ ^ 3)) : ℝ) : EReal) ≤
        extractable ε ρ) := by sorry

end MeasSmoothPA
