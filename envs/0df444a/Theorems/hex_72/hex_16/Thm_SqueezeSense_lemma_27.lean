-- Prove2me | Theorems.hex_72.hex_16.Thm_SqueezeSense_lemma_27
-- name    : SqueezeSense.lemma_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:57.205572+00:00
-- url     : https://prove2.me/theorems/72161e4e-b14f-5aa6-99a0-be559a65ae55
-- title:
--   Lemma 27 — a multi-block experiment is at most $\tau$ times as informative as a one-block experiment
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$, and let $\{q_s\}_{s\in\{0,1\}^T}$ be probability distributions over $\mathbb R^T$. Define
--   $$D=\sup_{\substack{a,b\in[-1,1]^T\\ a_j^2+b_j^2\le1}}\ \mathbb E_{s\neq0}\ \tfrac12\Big\|\big(\mathbb E_{m\sim q_s}-\mathbb E_{m\sim q_0}\big)\mathcal N\Big[\begin{pmatrix}a\cdot m\\ b\cdot m\end{pmatrix},\frac{\mathbb 1_2}{10z^2}\Big]\Big\|_1\qquad\text{(H61)}.$$
--   Then for every $\tau\in\mathbb N_+$ and admissible $a^{(1)},b^{(1)},\dots,a^{(\tau)},b^{(\tau)}$,
--   $$\mathbb E_{s\neq0}\ \tfrac12\Big\|\big(\mathbb E_{m_1,\dots,m_\tau\sim q_s}-\mathbb E_{m_1,\dots,m_\tau\sim q_0}\big)\mathcal N\Big[\begin{pmatrix}\sum_i a^{(i)}\cdot m_i\\ \sum_i b^{(i)}\cdot m_i\end{pmatrix},\frac{\mathbb 1_2}{10z^2}\Big]\Big\|_1\le\tau D\qquad\text{(H62)},$$
--   all expectations over independent samples.
--
--   Differences from the source:
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
--   - encoding: the supremum D (a real number in [0, 1]) → the supremum in ℝ≥0∞ over admissible (a, b); reason: the set is non-empty and the quantities lie in [0, 1], so the supremum is the paper's D
-- source:
--   arXiv:2609.38678v1, Lemma 27, p. 65

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 27: let `{q_s}` be probability distributions on `ℝ^T` and
`D = sup_{a,b: a_j² + b_j² ≤ 1} E_{s≠0} ½‖(E_{m∼q_s} - E_{m∼q_0}) N[(a·m, b·m), 1₂/(10z²)]‖₁` (H61).
Then for every `τ ≥ 1` and admissible `a^{(i)}, b^{(i)}`, with `m_1, …, m_τ` independent,
`E_{s≠0} ½‖(E_{q_s} - E_{q_0}) N[(Σ_i a^{(i)}·m_i, Σ_i b^{(i)}·m_i), 1₂/(10z²)]‖₁ ≤ τ D` (H62). -/
theorem lemma_27 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))) := by sorry

end SqueezeSense
