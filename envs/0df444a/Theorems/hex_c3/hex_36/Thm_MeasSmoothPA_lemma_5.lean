-- Prove2me | Theorems.hex_c3.hex_36.Thm_MeasSmoothPA_lemma_5
-- name    : MeasSmoothPA.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:52:23.524078+00:00
-- url     : https://prove2.me/theorems/c3367e63-7d8b-5419-9fa2-927822e2aa66
-- title:
--   Lemma 5 — classical case: $D_2^{\varepsilon,T}(p\|q)=\log\mathrm{Primal}(p,q,\varepsilon)$ (51) and the optimal sub-distribution $p'=\min(p,\gamma q)$ (52)
-- statement:
--   **Lemma 5 (Classical case).** For all probability distributions $p$ and all nonnegative distributions $q$ (on a finite alphabet, identified with diagonal operators) and $\varepsilon\in[0,1)$,
--   $$D_2^{\varepsilon,T}(p\|q)=\log\mathrm{Primal}(p,q,\varepsilon).\tag{51}$$
--   Furthermore, $D_2^{\varepsilon,T}(p\|q)=D_2(p'\|q)$, where $p'(x)=p(x)$ if $p(x)\le\gamma q(x)$ and $p'(x)=\gamma q(x)$ if $p(x)>\gamma q(x)$ (52), with $\gamma$ chosen so that $E_\gamma(p\|q)=\operatorname{Tr}(p-\gamma q)_+=\varepsilon$, that is, $\log\gamma=D_{\max}^{\varepsilon,\mathbb M}(p\|q)=D_{\max}(p'\|q)$.
--
--   **Formalization Note** $p$, $q$ are vectors on a finite type and $\mathrm{Primal}$, $D_{\max}^{\varepsilon,\mathbb M}$ are evaluated at the diagonal matrices $\operatorname{diag}(p)$, $\operatorname{diag}(q)$. The second part is stated for the least admissible $\gamma$ (see the reading below); such $\gamma$ is positive because $\operatorname{Tr}(p-0\cdot q)_+=1>\varepsilon$.
--
--   Differences from the source:
--   - reading: ε not quantified in Lemma 5 → ε ∈ [0, 1); reason: Lemma 5 is a step of the proof of Theorem 2 (p. 14), which fixes ε ∈ [0, 1)
--   - reading: γ 'chosen so that E_γ(p‖q) = Tr(p − γq)₊ = ε' → for every γ that is the least γ ≥ 0 with Σ_x max(p(x) − γq(x), 0) = ε; reason: the equation can have a whole interval of solutions, and only the least one gives log γ = D_max(p'‖q) (a larger γ on a flat stretch gives the same p' but a larger log γ); a solution exists exactly when Σ_{x: q(x)=0} p(x) ≤ ε, and otherwise D_2^{ε,T}(p‖q) = ∞ and the clause is vacuous (BRIEF.json pitfalls)
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 5, p. 16

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 5** (Classical case; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 5, p. 16). Let `p` be
a probability distribution and `q` a nonnegative distribution on a finite alphabet, `ε ∈ [0, 1)`,
both identified with diagonal operators. Then

* (51) `D_2^{ε,T}(p‖q) = log Primal(p, q, ε)`;
* (52) for `γ` the least `γ ≥ 0` with `E_γ(p‖q) = Tr(p - γq)₊ = ε`, and
  `p'(x) = p(x)` if `p(x) ≤ γ q(x)`, `p'(x) = γ q(x)` if `p(x) > γ q(x)`:
  `D_2^{ε,T}(p‖q) = D_2(p'‖q)` and `log γ = D_max^{ε,𝕄}(p‖q) = D_max(p'‖q)`.

(Such a `γ` exists exactly when `Σ_{x : q(x) = 0} p(x) ≤ ε`; otherwise the second part is vacuous and
`D_2^{ε,T}(p‖q) = ∞`.) -/
theorem lemma_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    cD2T ε p q =
        ENNReal.log (primal (diagonal fun x => (p x : ℂ)) (diagonal fun x => (q x : ℂ)) ε) ∧
      ∀ γ : ℝ, IsLeast {g : ℝ | 0 ≤ g ∧ ∑ x, max (p x - g * q x) 0 = ε} γ →
        cD2T ε p q = cD 2 (fun x => if p x ≤ γ * q x then p x else γ * q x) q ∧
        ((Real.log γ : ℝ) : EReal) =
          DmaxεM ε (diagonal fun x => (p x : ℂ)) (diagonal fun x => (q x : ℂ)) ∧
        ((Real.log γ : ℝ) : EReal) =
          cDmax (fun x => if p x ≤ γ * q x then p x else γ * q x) q := by sorry

end MeasSmoothPA
