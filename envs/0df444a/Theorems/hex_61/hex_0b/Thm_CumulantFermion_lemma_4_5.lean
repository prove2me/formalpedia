-- Prove2me | Theorems.hex_61.hex_0b.Thm_CumulantFermion_lemma_4_5
-- name    : CumulantFermion.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:17.985505+00:00
-- url     : https://prove2.me/theorems/610bfb4f-62fd-5120-9589-4e170a37589e
-- title:
--   Lemma 4.5 — the $\gamma_1$- and $\gamma_2$-uniform determinant bounds of $M_1$, $M_2$ give the $(\gamma_1+\gamma_2)$-uniform bound of $M_1+M_2$
-- statement:
--   For any index set $X$ and complex $X\times X$ matrices $M_1,M_2$: if $M_1$ satisfies the $\gamma_1$-uniform and $M_2$ the $\gamma_2$-uniform determinant bound ($\gamma_1,\gamma_2\ge0$), then $M_1+M_2$ satisfies the $(\gamma_1+\gamma_2)$-uniform determinant bound.
--
--   Differences from the source:
--   - reading: γ_1, γ_2 (unsigned) → 0 ≤ γ_1, 0 ≤ γ_2; reason: a uniform determinant bound constant is a nonnegative bound (the proof uses (γ_1+γ_2)^{2n} ≥ Σ binom(2n,2p) γ_1^{2p}γ_2^{2(n−p)}); with γ_1 = 1, γ_2 = −1 the conclusion would read |det| ≤ 0
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.5, p. 44

import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.5.** If the `X × X`-matrices `M₁` and `M₂` satisfy the `γ₁`- and `γ₂`-uniform determinant
bounds (`γ₁, γ₂ ≥ 0`), then `M₁ + M₂` satisfies the `(γ₁ + γ₂)`-uniform determinant bound
(arXiv:2512.12010v2, Lemma 4.5, p. 44; Definition 8). -/
theorem lemma_4_5 {X : Type*} (M₁ M₂ : X → X → ℂ) (γ₁ γ₂ : ℝ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hM₁ : HasUniformDetBound M₁ γ₁) (hM₂ : HasUniformDetBound M₂ γ₂) :
    HasUniformDetBound (fun x y => M₁ x y + M₂ x y) (γ₁ + γ₂) := by sorry

end CumulantFermion
