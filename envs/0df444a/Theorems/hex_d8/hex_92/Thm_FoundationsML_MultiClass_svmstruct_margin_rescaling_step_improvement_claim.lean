-- Prove2me | Theorems.hex_d8.hex_92.Thm_FoundationsML_MultiClass_svmstruct_margin_rescaling_step_improvement_claim
-- name    : FoundationsML.MultiClass.svmstruct_margin_rescaling_step_improvement_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:20.138607+00:00
-- url     : https://prove2.me/theorems/d8922f89-cb24-5442-8335-cf6f086ca3d5
-- title:
--   Claimed $\mathrm{SVM}^{\triangle m}_1$ step improvement $\delta\Theta\ge\varepsilon^2/8R_i^2$ (Tsochantaridis et al., Prop. 17, as printed; false)
-- statement:
--   This is Proposition 17 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005) **as printed**. The claim is **false**; it is recorded here so that it can be refuted. The corrected statement, which carries the additional term $C\varepsilon/(2n)$, is proved separately.
--
--   The setting is the margin-rescaled, linear-slack structural SVM $\mathrm{SVM}^{\triangle m}_1$. There are $n\ge1$ training instances and $C>0$. The dual variables $\alpha_r$ are indexed by a finite set of pairs $r=(i,y)$, each with an instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$, and a loss $\triangle_r>0$. The dual problem maximizes
--   $$
--   \Theta(\alpha)=\sum_r\triangle_r\alpha_r-\frac12\Bigl\|\sum_r\alpha_rv_r\Bigr\|^2
--   $$
--   subject to $\alpha\ge0$ and $\sum_{i(r)=i}\alpha_r\le C/n$ for every $i$. Take $\alpha$ feasible, $w=\sum_r\alpha_rv_r$, and $\hat r$ with $\alpha_{\hat r}=0$. Let $\xi\ge0$ be such that the active indices of instance $i(\hat r)$ satisfy $\triangle_r-\langle w,v_r\rangle=\xi$, and $\triangle_{\hat r}-\langle w,v_{\hat r}\rangle\ge\xi+\varepsilon$ with $\varepsilon>0$. Let $R\ge\|v_r\|$ on that instance.
--
--   The printed claim is that some feasible $\alpha'$ satisfies
--   $$
--   \Theta(\alpha')-\Theta(\alpha)\ \ge\ \frac{\varepsilon^2}{8R^2}.
--   $$
--
--   **Formalization Note** The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`. The hypotheses are exactly those of the corrected theorem, which also gives the bound $\min\{C\varepsilon/(2n),\varepsilon^2/(8R^2)\}$.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1, Proposition 17, p. 1469 (dual from Proposition 9, p. 1462)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem svmstruct_margin_rescaling_step_improvement_claim {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (hα0 : ∀ r, 0 ≤ α r)
    (hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r ≤ C / n)
    (r₀ : I) (hr₀ : α r₀ = 0) (ξ ε R : ℝ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (hact : ∀ r, own r = own r₀ → 0 < α r → Δ r - inner ℝ (∑ q, α q • v q) (v r) = ξ)
    (hviol : ξ + ε ≤ Δ r₀ - inner ℝ (∑ q, α q • v q) (v r₀)) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, Δ r * a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r ≤ C / n) ∧
      ε ^ 2 / (8 * R ^ 2) ≤ Θ α' - Θ α := by sorry

end FoundationsML.MultiClass
