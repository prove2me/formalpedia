-- Prove2me | Theorems.hex_70.hex_b1.Thm_PriorAgnosticAgg_RegGen_finite_structure_ge
-- name    : PriorAgnosticAgg.RegGen_finite_structure_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:06:15.72919+00:00
-- url     : https://prove2.me/theorems/70b1fa4d-f1b5-5b73-a1ee-199253249daa
-- title:
--   Every finite information structure lower-bounds $\mathrm{Reg}_{\{0,1\}}$ and $R_{\mathrm{Gen}}$
-- statement:
--   **Every finite information structure gives an explicit lower bound on the worst-case regret.** Consider the robust aggregation problem of Section 4.2 with binary state $\theta\in\{0,1\}$. Let $\mathrm{Reg}_{\{0,1\}}(f)$ and $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over structures with states $\{0,1\}$ and over all binary-state structures, respectively.
--
--   Let $m,n\ge1$ and let $w(\theta,i,j)\ge0$, for $\theta\in\{0,1\}$, $i\in\{1,\dots,m\}$ and $j\in\{1,\dots,n\}$, be a joint distribution of the state and the two experts' signals, so that $\sum_{\theta,i,j}w(\theta,i,j)=1$. Write $w(i,j)=w(0,i,j)+w(1,i,j)$. The experts' reports and the omniscient forecast are
--   $$x_1(i)=\frac{\sum_{j'}w(1,i,j')}{\sum_{j'}w(i,j')},\qquad x_2(j)=\frac{\sum_{i'}w(1,i',j)}{\sum_{i'}w(i',j)},\qquad x^*(i,j)=\frac{w(1,i,j)}{w(i,j)},$$
--   with the convention $0/0=0$ on null signals. Then
--   $$\sum_{i=1}^m\sum_{j=1}^n w(i,j)\,\bigl(f(x_1(i),x_2(j))-x^*(i,j)\bigr)^2\ \le\ \mathrm{Reg}_{\{0,1\}}(f)\ \le\ R_{\mathrm{Gen}}(f).$$
--
--   The left side is the expected squared regret of $f$ on this structure. This is the basic tool for proving that a given aggregator is *not* minimax-optimal: exhibiting one finite structure on which the left side exceeds $\tfrac14$ suffices. The parity structures (two binary signals with a symmetric profile) are the special case $m=n=2$. The general statement allows asymmetric signal accuracies and more than two signals per expert.
--
--   **Formalization Note.** States are indexed by `Bool` (`false ↦ 0`, `true ↦ 1`) and signals by `Fin m`, `Fin n`. Lean's division satisfies $x/0=0$, which matches the convention above. $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`.
-- source:
--   arXiv:2604.24517v2, Section 2 (model: information structures, regret, eq. (1)) and Section 4.2 / Corollary 4.2 (p. 18-19): general information structures

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_finite_structure_ge (f : ℝ → ℝ → ℝ) (m n : ℕ) (w : Bool → Fin m → Fin n → ℝ)
    (hw : ∀ b i j, 0 ≤ w b i j) (h1 : ∑ b, ∑ i, ∑ j, w b i j = 1) :
    ((∑ i, ∑ j, (w false i j + w true i j) *
        (f ((∑ j', w true i j') / ∑ j', (w false i j' + w true i j'))
           ((∑ i', w true i' j) / ∑ i', (w false i' j + w true i' j))
          - w true i j / (w false i j + w true i j)) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((∑ i, ∑ j, (w false i j + w true i j) *
        (f ((∑ j', w true i j') / ∑ j', (w false i j' + w true i j'))
           ((∑ i', w true i' j) / ∑ i', (w false i' j + w true i' j))
          - w true i j / (w false i j + w true i j)) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
