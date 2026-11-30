-- Prove2me | Theorems.hex_d7.hex_f2.Thm_FoundationsML_MultiClass_bagging_noisy_coordinates_example
-- name    : FoundationsML.MultiClass.bagging_noisy_coordinates_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:31.798296+00:00
-- url     : https://prove2.me/theorems/d7f24c96-f97a-5837-8dde-6cc74b5a77fe
-- title:
--   Seven noisy coordinates: majority vote is Bayes-optimal with error $0.2728\%$; single coordinates err $10\%$ (Schapire et al., Sec. 5.2)
-- statement:
--   This formalizes the example in Section 5.2 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, p. 18). It illustrates bias and variance under the definitions of Kong and Dietterich (Appendix C, p. 30).
--
--   **Distribution.** The label $y\in\{-1,+1\}$ is uniform. Given $y$, the instance $x\in\{-1,+1\}^7$ has independent coordinates, each equal to $y$ with probability $0.9$ and to $-y$ with probability $0.1$. So
--   $$
--   p(y,x)=\frac12\prod_{i=1}^7\big(0.9\cdot\mathbf 1[x_i=y]+0.1\cdot\mathbf 1[x_i\ne y]\big).
--   $$
--   The prediction error of a classifier $C$ is $PE(C)=\Pr_{(x,y)\sim p}[C(x)\ne y]$.
--
--   **Statement.** Let $\operatorname{maj}(x)$ be the majority vote of the seven coordinates. Then:
--
--   1. $p$ is a probability distribution: its weights sum to $1$.
--   2. The majority vote is Bayes optimal: $PE(\operatorname{maj})\le PE(C)$ for every classifier $C:\{-1,+1\}^7\to\{-1,+1\}$.
--   3. $PE(\operatorname{maj})=\dfrac{341}{125000}=0.2728\%$ ("roughly 0.3%" in the paper).
--   4. Every single-coordinate classifier $x\mapsto x_i$ has $PE=\dfrac1{10}$.
--   5. Consider a learning algorithm that always outputs a single coordinate. Its training sets are drawn from any finite distribution with weights $w_s$, and on training set $s$ it outputs coordinate $A(s)$. Then
--   $$
--   \mathbb E_s\big[PE(x\mapsto x_{A(s)})\big]-PE(\operatorname{maj})=\frac{12159}{125000}=9.7272\% .
--   $$
--
--   In the paper's example the aggregate predictor $C_A$ is the majority vote over the coordinates, since by symmetry every coordinate is equally likely to be chosen. By item 2 it coincides with the Bayes rule $C^*$, so the Kong–Dietterich bias $PE(C_A)-PE(C^*)$ is $0$. By item 5 the variance $\mathbb E_S[PE(C_S)]-PE(C_A)$ is about $9.7\%$, which "strongly dominates the expected error rate of $10\%$".
--
--   **Formalization Note.** Labels and coordinates are Boolean, with $\mathrm{true}$ for $+1$. The majority vote outputs $\mathrm{true}$ iff at least $4$ of the $7$ coordinates are $\mathrm{true}$. The distribution over training sets is an arbitrary family of weights summing to $1$; only its total mass matters.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 5.2 'Bagging and variance reduction', p. 18 (y uniform in {-1,+1}, x in {-1,+1}^7 with independent coordinates equal to y w.p. 0.9; the majority vote over the coordinates is Bayes optimal, bias zero, prediction error roughly 0.3%, variance about 9.7%), with the Kong-Dietterich definitions of Appendix C, p. 30

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem bagging_noisy_coordinates_example :
    let p : Bool → (Fin 7 → Bool) → ℝ := fun y x =>
      (1 / 2) * ∏ i, (if x i = y then (9 / 10 : ℝ) else 1 / 10)
    let PE : ((Fin 7 → Bool) → Bool) → ℝ := fun C => ∑ y, ∑ x, if C x ≠ y then p y x else 0
    let maj : (Fin 7 → Bool) → Bool := fun x => decide (4 ≤ (univ.filter fun i => x i = true).card)
    (∑ y, ∑ x, p y x = 1) ∧
    (∀ C : (Fin 7 → Bool) → Bool, PE maj ≤ PE C) ∧
    PE maj = 341 / 125000 ∧
    (∀ i : Fin 7, PE (fun x => x i) = 1 / 10) ∧
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (A : ι → Fin 7), ∑ s, w s = 1 →
      (∑ s, w s * PE (fun x => x (A s))) - PE maj = 12159 / 125000) := by sorry

end FoundationsML.MultiClass
