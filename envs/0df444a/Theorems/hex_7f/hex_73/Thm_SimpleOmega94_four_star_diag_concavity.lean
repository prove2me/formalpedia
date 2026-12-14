-- Prove2me | Theorems.hex_7f.hex_73.Thm_SimpleOmega94_four_star_diag_concavity
-- name    : SimpleOmega94.four_star_diag_concavity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T16:16:51.403875+00:00
-- url     : https://prove2.me/theorems/7f730b4e-bbbe-50a1-9227-d71f42ea32cf
-- title:
--   Diagonal concavity of c_01 and exact supremum formula (Lemma 4.3)
-- statement:
--   **Lemma 4.3 (Diagonal Concavity of $c_{01}$ and Exact Supremum Formula):**
--
--   Let $K$ be an infinite field and $H$ a positive-scale $4$-star price over $K$ with pairwise distances $d(i, j) = a_i + a_j$ for symmetric weights $a = (1, 1, b, b)$ ($b > 0$). Let $P_\ell(t)$ be the polynomial-multiplication profile of $H$ and $c_{01}(t)$ its asymptotic limit as $t_1 \to \infty$ after subtracting $d(0, 1)\log t_1$, assuming $(2 \leftrightarrow 3)$-symmetry of $c_{01}$. Set $b_{23} := \frac{2 b^2}{1 + b}$, $\Delta_4 := D(H) - (2 + b_{23})$, $B_{23} := D(H) - 2$, and $u := (\frac{1}{1+b}, \frac{1}{1+b}, \frac{b}{1+b}, \frac{b}{1+b})$. Then for all $t_2, t_3 > 0$,
--   \[
--     c_{01}(1, 1, t_2, t_3) - b(t_2 + t_3) \;\le\; c_{01}(u) + B_{23} \log\!\Bigl(1 + \frac{\Delta_4}{b_{23}}\Bigr) - B_{23},
--   \]
--   with exact equality attained on the diagonal $t_2 = t_3 = \frac{B_{23}}{2b} > 0$.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Lemma 4.3 (Diagonal concavity of `c_{01}` and supremum formula):**
For a positive-scale `4`-star price `H` over an infinite field `K` with pairwise distances
`d(i, j) = a_i + a_j` for `a = ![1, 1, b, b]` (`b > 0`), `(2 ↔ 3)`-symmetry of `c_{01}` implies
the exact supremum formula for `c_{01}(1, 1, t_2, t_3) - b (t_2 + t_3)` attained at
`t_2 = t_3 = (H.scale - 2) / (2 b)`. -/
theorem four_star_diag_concavity
    (K : Type) [Field K] [Infinite K]
    (H : ScalePrice K 4 (by omega)) (b : ℝ) (hb : 0 < b)
    (hdist : ∀ i j : Fin 4, i ≠ j →
      Price.dist (some H) i j =
        (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont : ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t')
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 0 1 (fun j => lam * t j) =
        c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam)
    (hclim : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t)))
    (hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) :
    let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + b₂₃)
    let B₂₃ : ℝ := H.scale - 2
    let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
    (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
      c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
    (0 < B₂₃ / (2 * b) ∧
      c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) := by
  sorry

end SimpleOmega94
