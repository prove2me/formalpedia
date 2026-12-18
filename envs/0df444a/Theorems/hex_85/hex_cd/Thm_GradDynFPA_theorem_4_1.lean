-- Prove2me | Theorems.hex_85.hex_cd.Thm_GradDynFPA_theorem_4_1
-- name    : GradDynFPA.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:48.29707+00:00
-- url     : https://prove2.me/theorems/85cd8c89-efc5-5fc1-91d2-cb4d52692e84
-- title:
--   Theorem 4.1 (corrected: the regret bound is the per-round average along the iterates) — the cubic potential g^{S,c} is tangential and online gradient ascent has low regret against it
-- statement:
--   Let $\alpha$ be a finite set, $S \subsetneq \alpha$, and let $c \in \mathbb R^\alpha$ satisfy (1) $c(a) = 0$ for $a \in S$, (2) $\sum_a c(a) = 0$, (3) $c(a) \in [-2/(|\alpha\setminus S| + 1), 1]$ for $a \in \alpha \setminus S$. Let $g^{S,c}(x) = h^S(x)(1 - c^Tx)$ with $h^S$ from (7).
--
--   1. $g^{S,c}$ is tangential over $\Delta(\alpha)$: $\nabla g^{S,c}(x) \in \mathcal{TC}_{\Delta(\alpha)}[x]$ for every $x \in \Delta(\alpha)$.
--   2. Let $G \ge 0$, $T \ge 1$, positive non-increasing step sizes $\eta_1 \ge \dots \ge \eta_T > 0$, $x^1 \in \Delta(\alpha)$, and any payoff gradients $p^1, \dots, p^T$ (possibly chosen adaptively) with $\|p^t\| \le G$. The online gradient ascent iterates $x^{t+1} = \Pi_{\Delta(\alpha)}[x^t + \eta_t p^t]$ satisfy
--   $$\frac1T\sum_{t=1}^T \big\langle \nabla g^{S,c}(x^t), p^t\big\rangle \ \le\ \frac{4(2 + \|c\|)}{T\eta_T} + \frac{\sum_{t=1}^T \eta_t}{T}\cdot 4(1 + 2\|c\|)G^2.$$
--
--   Differences from the source:
--   - correction: ∑_{t=1}^T ⟨∇g^{S,c}(x), pᵗ⟩ ≤ 4(2 + ‖c‖)/(Tη_T) + (∑_t η_{it}/T)·4(1 + 2‖c‖)G² (left side not divided by T, x not indexed by t) → (1/T) ∑_{t=1}^T ⟨∇g^{S,c}(xᵗ), pᵗ⟩ ≤ the printed right side, on the online gradient ascent iterates; reason: the proof applies Proposition 2.1 with G_h = 4 + 2‖c‖ and L_h = 2 + 4‖c‖, giving (2G_h/η_T + 2L_hG²∑_t η_t)/T, which is the printed right side; as printed the claim is false: α = {s, a}, S = {s}, c = 0, pᵗ = (0, G), η_t = 1/√T gives an unnormalised left side of about √T along the iterates (TG for the fixed point x = e_s) against a right side O(1/√T)
--   - reading: η_{it} in the bound → η_t, the single learner's step size; reason: only one learner; the index i is a leftover of the multi-player notation
--   - encoding: "against any sequence of payoff gradients pᵗ such that ‖pᵗ‖ ≤ G" → an arbitrary sequence p : ℕ → ℝ^α with ‖pᵗ‖ ≤ G for t ≤ T, quantified after the iterates' recursion; reason: covers adaptively chosen payoff gradients, as in the paper's use (pᵗ = ∇ᵢuᵢ(xᵗ))
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Theorem 4.1, p. 18 (PDF 18); derivation of the conditions on c, pp. 17–18

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

/-!
# Theorem 4.1 — tangential cubic potentials and online gradient ascent

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Theorem 4.1, p. 18 (PDF 18); derivation pp. 17–18.
-/

namespace GradDynFPA

open Finset

/-- **Theorem 4.1** (arXiv:2606.05108v1, p. 18), corrected in the normalisation of the bound. Let `α`
be a finite set and `S ⊊ α`, and let `c ∈ ℝ^α` satisfy (1) `c(a) = 0` for `a ∈ S`,
(2) `∑ₐ c(a) = 0`, (3) `c(a) ∈ [−2/(|α \ S| + 1), 1]` for `a ∈ α \ S`. Then
1. `g^{S,c}(x) = hˢ(x)(1 − cᵀx)` is tangential over `Δ(α)`;
2. against any sequence of payoff gradients `p¹, …, pᵀ` with `‖pᵗ‖ ≤ G`, online gradient ascent
   `xᵗ⁺¹ = Π_{Δ(α)}[xᵗ + ηₜ pᵗ]` (`x¹ ∈ Δ(α)`, positive non-increasing `ηₜ`) satisfies
   `(1/T) ∑_{t=1}^T ⟨∇g^{S,c}(xᵗ), pᵗ⟩ ≤ 4(2 + ‖c‖)/(T η_T) + ((∑_{t=1}^T ηₜ)/T) · 4(1 + 2‖c‖)G²`. -/
theorem theorem_4_1 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S ⊂ univ)
    (c : α → ℝ) (hc1 : ∀ a ∈ S, c a = 0) (hc2 : ∑ a, c a = 0)
    (hc3 : ∀ a ∉ S, -2 / (((univ \ S).card : ℝ) + 1) ≤ c a ∧ c a ≤ 1) :
    IsTangentialS (gS S c) ∧
    ∀ (G : ℝ) (T : ℕ) (η : ℕ → ℝ) (p : ℕ → α → ℝ) (x : ℕ → α → ℝ),
      0 ≤ G → 1 ≤ T → (∀ t ∈ Icc 1 T, l2 (p t) ≤ G) → IsOGAPath η p T x →
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, dotp (vgrad (gS S c) (x t)) (p t) ≤
          4 * (2 + l2 c) / ((T : ℝ) * η T) +
            (∑ t ∈ Icc 1 T, η t) / (T : ℝ) * (4 * (1 + 2 * l2 c) * G ^ 2) := by sorry

end GradDynFPA
