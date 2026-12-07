-- Prove2me | Theorems.hex_96.hex_53.Thm_AdessoEoF_lemma_S5
-- name    : AdessoEoF.lemma_S5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:19.901577+00:00
-- url     : https://prove2.me/theorems/9653068a-954c-5133-9f40-7a105575414c
-- title:
--   Lemma S5 — $M(x)\ge0$, its kernel, and $M(x)\ge\gamma K(x)$
-- statement:
--   Let $\alpha,\beta,\kappa>0$ with $\alpha\beta\ge\kappa^2$ and $q=e^{-w}$ with $w$ as in Eq. (S79), and let $M(x)$, $K(x)$ be the $2\times2$ matrices of Eqs. (S92), (S94). Then
--
--   1. $M(x)\ge0$ for all real $x$;
--   2. $\ker M(x)=\{0\}$ for $x\ne w$;
--   3. $\ker M(w)=\mathrm{span}\{(1,1)\}$;
--   4. there is $\gamma>0$, depending only on $\alpha,\beta,\kappa$, such that $M(x)\ge\gamma K(x)$ for all $x$.
--
--   This matrix inequality yields the rigidity of minimizers in the proof of Theorem 2.
--
--   Differences from the source:
--   - encoding: $\ker M(x)=\{0\}$, $\ker M(w)=\mathrm{span}\{(1,1)\}$ → $M(x)z=0\Rightarrow z=0$; $M(w)z=0\iff z\in\mathbb R(1,1)$, for real vectors $z$; reason: same content for real symmetric matrices
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Lemma S5, p. 14, with Eqs. (S92), (S94)

import Mathlib
import Definitions.hex_5f.hex_c6.Def_AdessoEoF_MinPrinciple

open Matrix

namespace AdessoEoF

/-- **Lemma S5 (the matrix inequality).** arXiv:2608.01909v3, Lemma S5, p. 14, with `M(x)`, `K(x)`
of Eqs. (S92), (S94). Let `α, β, κ > 0` with `αβ ≥ κ²` and `q = e^{−w}`, `w` the positive root of
`κ cosh w − w = (α + β)/2`. Then
1. `M(x) ≥ 0` for all real `x`;
2. `ker M(x) = {0}` for `x ≠ w`;
3. `ker M(w) = span{(1, 1)}`;
4. there is `γ > 0`, depending only on `α, β, κ`, with `M(x) ≥ γ K(x)` for all real `x`. -/
theorem lemma_S5 (α β κ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (hαβ : κ ^ 2 ≤ α * β) :
    (∀ x : ℝ, (Mmat α β κ x).PosSemidef) ∧
    (∀ x : ℝ, x ≠ calibW α β κ → ∀ z : Fin 2 → ℝ, Mmat α β κ x *ᵥ z = 0 → z = 0) ∧
    (∀ z : Fin 2 → ℝ, Mmat α β κ (calibW α β κ) *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • ![1, 1]) ∧
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : ℝ, (Mmat α β κ x - γ • Kmat α β κ x).PosSemidef := by sorry

end AdessoEoF
