-- Prove2me | Theorems.hex_9d.hex_e6.Thm_MeasSmoothPA_theorem_16
-- name    : MeasSmoothPA.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:32.86723+00:00
-- url     : https://prove2.me/theorems/9de6a3fa-7760-5778-98ce-472a3501ee64
-- title:
--   Theorem 16 (goal) — Rényi one-shot achievability (109) and error exponent (110)
-- statement:
--   **Theorem 16.** Let $\rho_{XE}$ be a classical–quantum state. For all $\alpha\in(1,2]$, under any 2*-universal family of hash functions $f:\mathcal X\to\mathcal Z$,
--   $$\mathbb E_f\frac12\Big\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\Big\|_1\le4^{-\frac{\alpha-1}\alpha}\exp\Big(-\frac{\alpha-1}\alpha\big(H_\alpha^{\mathbb M,\uparrow}(X|E)_\rho-\log|\mathcal Z|\big)\Big)\le\exp\Big(-\frac{\alpha-1}\alpha\big(H_\alpha^{\mathbb M,\uparrow}(X|E)_\rho-\log|\mathcal Z|\big)\Big).\tag{109}$$
--   Consequently, for any given rate $R<H(X|E)_\rho$, there exists a sequence of randomness extraction protocols such that $\ell_{\varepsilon_n}(\rho_{XE}^{\otimes n})=nR$ for all $n$ and
--   $$\liminf_{n\to\infty}-\frac1n\log\varepsilon_n\ge\sup_{\alpha\in(1,2]}\frac{\alpha-1}\alpha\big(\tilde H_\alpha^\uparrow(X|E)_\rho-R\big).\tag{110}$$
--
--   **Formalization Note** (110) is rendered as: for every $R<H(X|E)_\rho$ there are distributions on hash functions $f_n:\mathcal X^n\to\mathcal Z_n$, $|\mathcal Z_n|=\lceil\exp(nR)\rceil$, whose expected errors $\varepsilon_n=\mathbb E_{f_n}\frac12\|\rho^{f_n}_{Z_nE^n}-\frac{\mathbb 1}{|\mathcal Z_n|}\otimes\rho_E^{\otimes n}\|_1$ satisfy the liminf bound. $H(X|E)_\rho=-D(\rho_{XE}\|\mathbb 1_X\otimes\rho_E)$ is real.
--
--   Differences from the source:
--   - reading: the statement does not name ρ_XE → any CQ state ρ_XE (hypothesis IsCQState ρ); reason: Sections IV-V concern a CQ state ρ_XE throughout (p. 9), as Theorem 14 and Proposition 21 state explicitly
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - encoding: a family F of hash functions f : X → Z with a distribution μ_F; 𝔼_f the expectation; |Z| ≥ 1 → HashFamily X Z: a probability vector on all functions X → Z, 𝔼_f g = Σ_f w(f) g(f); Z any finite nonempty type; reason: expectations only depend on the induced distribution on functions (p. 9), and every distribution on functions is induced by a family
--   - encoding: output alphabet Z with |Z| elements → Z : Type with [Fintype Z] [Nonempty Z] (theorem quantifies over all such Z); reason: Lean convention for a finite set of size |Z| ≥ 1
--   - encoding: real-valued expected error compared with a bound that may be +∞ → ENNReal.ofReal of the expected error ≤ a bound in ℝ≥0∞ (0·∞ = 0 only at |Z| = 1, where the left side is 0); reason: avoids truncation of +∞; at |Z| = 1 the left side is 0, so the convention changes no instance
--   - reading: ℓ_{ε_n}(ρ^{⊗n}) = nR, ε(ρ^{⊗n}, nR): output size exp(nR) → output alphabet Fin ⌈exp(nR)⌉ for every n; reason: exp(nR) need not be an integer; ⌈·⌉ changes log|Z_n| by at most log 2 and no exponent (planning reading, BRIEF.json pitfalls)
--   - encoding: −(1/n) log ε_n with liminf/limsup and sup over α → EReal: −((1/n : ℝ) : EReal) * ENNReal.log (ofReal ε_n), Filter.liminf/limsup atTop, ⨆ over the α-interval; reason: −log 0 = +∞ and the suprema may be +∞; the n = 0 term does not affect liminf/limsup
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Theorem 16, p. 30

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Theorem 16** (Regula–Tomamichel, arXiv:2603.04493v5, Theorem 16, p. 30). Let `ρ_XE` be a
classical–quantum state.

(109) For all `α ∈ (1, 2]` and any 2*-universal family of hash functions `f : X → Z` (`|Z| ≥ 1`),
`𝔼_f ½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁ ≤ 4^{-(α-1)/α} exp(-(α-1)/α (H_α^{𝕄,↑}(X|E)_ρ - log|Z|))
  ≤ exp(-(α-1)/α (H_α^{𝕄,↑}(X|E)_ρ - log|Z|))`.

(110) For every rate `R < H(X|E)_ρ` there is a sequence of randomness extraction protocols —
distributions on hash functions `f_n : X^n → Z_n` for `ρ_XE^{⊗n}`, extracting `nR` (read as output
size `|Z_n| = ⌈exp(nR)⌉`) — whose errors `ε_n = 𝔼_{f_n} ½‖ρ^{f_n}_{Z_n E^n} - 𝟙/|Z_n| ⊗ ρ_E^{⊗n}‖₁`
satisfy `liminf_{n→∞} -(1/n) log ε_n ≥ sup_{α ∈ (1,2]} (α-1)/α (H̃_α^↑(X|E)_ρ - R)`
(in `EReal`, `-log 0 = +∞`). -/
theorem theorem_16 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) :
    (∀ α : ℝ, 1 < α → α ≤ 2 →
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] [Nonempty Z] (F : HashFamily X Z),
        F.IsTwoStarUniversal →
        ENNReal.ofReal (F.expect fun f => hashErr f ρ) ≤
            ENNReal.ofReal ((4 : ℝ) ^ (-(α - 1) / α)) *
              EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
                (HαMup α (cqOp ρ) - ((Real.log (Fintype.card Z) : ℝ) : EReal))) ∧
        ENNReal.ofReal ((4 : ℝ) ^ (-(α - 1) / α)) *
              EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
                (HαMup α (cqOp ρ) - ((Real.log (Fintype.card Z) : ℝ) : EReal))) ≤
            EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
              (HαMup α (cqOp ρ) - ((Real.log (Fintype.card Z) : ℝ) : EReal)))) ∧
    (∀ R : ℝ, R < condEntVN (cqOp ρ) →
      ∃ F : (n : ℕ) → HashFamily (Fin n → X) (Fin ⌈Real.exp (n * R)⌉₊),
        (⨆ α ∈ Set.Ioc (1 : ℝ) 2,
            (((α - 1) / α : ℝ) : EReal) * (sandUp α (cqOp ρ) - (R : EReal))) ≤
          Filter.liminf (fun n : ℕ => -(((n : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal ((F n).expect fun f => hashErr f (cqPow ρ n))))
            Filter.atTop) := by sorry

end MeasSmoothPA
