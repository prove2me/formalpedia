-- Prove2me | Theorems.hex_d8.hex_84.Thm_KidneyCore_transport_rounding
-- name    : KidneyCore.transport_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:15.606207+00:00
-- url     : https://prove2.me/theorems/d8840ebc-dee7-5f4b-95f1-968f0c93cfbd
-- title:
--   Integral rounding of a class-to-organization assignment with small total deficit
-- statement:
--   Let $N$ (organizations) and $\Theta$ (classes) be finite sets. Suppose we are given integer supplies $S_\theta\ge 0$ ($\theta\in\Theta$), integer capacities $n_{i,\theta}\ge 0$, integer targets $b_i\ge 0$ ($i\in N$), and a fractional assignment $F_{i,\theta}$ with
--
--   $$0\le F_{i,\theta}\le n_{i,\theta},\qquad \sum_{i\in N}F_{i,\theta}=S_\theta\quad(\theta\in\Theta).$$
--
--   Then there is an integral assignment $m_{i,\theta}\in\mathbb N$ with $m_{i,\theta}\le n_{i,\theta}$ and $\sum_i m_{i,\theta}=S_\theta$ for every class, whose total truncated deficit is at most that of $F$ plus one:
--
--   $$\sum_{i\in N}\Big(b_i-\sum_{\theta}m_{i,\theta}\Big)^+\ \le\ \sum_{i\in N}\Big(b_i-\sum_{\theta}F_{i,\theta}\Big)^+ + 1 .$$
--
--   This is the integral transportation step (Step 1) of the aggregate-pattern rounding in Lemma 9: the selected utility-bearing slots of each class are distributed integrally among organizations, losing at most one unit of total utility deficit compared with the fractional distribution. The paper argues via an integral maximum-profit flow; the same conclusion follows from Hoffman's circulation theorem with integral bounds.
--
--   **Formalization Note** The left-hand side uses natural-number (truncated) subtraction, which equals the positive part $(\cdot)^+$.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, Appendix C.1, proof of Lemma 9, Step 1 (pp. 44, eqs. (4)-(5)); used again in the proof of Theorem 7, Appendix C.2, p. 46.

import Mathlib

namespace KidneyCore

theorem transport_rounding {Org Θ : Type*} [Fintype Org] [Fintype Θ]
    (S : Θ → ℕ) (n : Org → Θ → ℕ) (b : Org → ℕ) (F : Org → Θ → ℝ)
    (hF0 : ∀ i θ, 0 ≤ F i θ) (hFn : ∀ i θ, F i θ ≤ n i θ) (hFS : ∀ θ, ∑ i, F i θ = S θ) :
    ∃ m : Org → Θ → ℕ, (∀ i θ, m i θ ≤ n i θ) ∧ (∀ θ, ∑ i, m i θ = S θ) ∧
      ((∑ i, (b i - ∑ θ, m i θ : ℕ) : ℕ) : ℝ) ≤
        (∑ i, max 0 ((b i : ℝ) - ∑ θ, F i θ)) + 1 := by sorry

end KidneyCore
