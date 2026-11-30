-- Prove2me | Theorems.hex_69.hex_d6.Thm_FoundationsML_MultiClass_proj1_kernel_class_eq_ball
-- name    : FoundationsML.MultiClass.proj1_kernel_class_eq_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:23.674933+00:00
-- url     : https://prove2.me/theorems/69d6f2e5-fb64-5aa7-90dc-eec0cc182a2e
-- title:
--   $\Pi_1(H_{K,p})$ is the $\Lambda$-ball of linear scorers for every $p\ge1$ (Exercise 9.2)
-- statement:
--   This answers the first question of Exercise 9.2 ("for which value of $p\ge1$ is the bound of proposition 9.3 tightest?"): the class $\Pi_1(H_{K,p})$, whose Rademacher complexity Proposition 9.3 bounds, is the same for every $p\ge1$.
--
--   Let $\Phi:\mathcal X\to\mathbb H$ be a feature map into a real inner product space, $k\ge1$, $\Lambda\in\mathbb R$, and $p\ge1$. Let
--   $$
--   H_{K,p}=\{(x,y)\mapsto w_y\cdot\Phi(x):\ W=(w_1,\dots,w_k),\ \|W\|_{\mathbb H,p}\le\Lambda\},\qquad\|W\|_{\mathbb H,p}=\Bigl(\sum_{l=1}^k\|w_l\|^p\Bigr)^{1/p}.
--   $$
--   Then
--   $$
--   \Pi_1(H_{K,p})=\{x\mapsto w\cdot\Phi(x):\ w\in\mathbb H,\ \|w\|\le\Lambda\}.
--   $$
--
--   Consequently $\mathfrak R_m(\Pi_1(H_{K,p}))$ does not depend on $p$. The bound $\sqrt{r^2\Lambda^2/m}$ of Proposition 9.3, and with it the margin bound (9.11) of Corollary 9.4, is therefore the same for all $p\ge1$. Since $\|W\|_{\mathbb H,p}$ is nonincreasing in $p$, the family $H_{K,p}$ grows with $p$, so the bound is most favorable relative to the size of the family for large $p$.
--
--   **Formalization Note** $\|W\|_{\mathbb H,p}$ is `GroupNormLp p W` and $H_{K,p}$ is `KernelHypothesisClass Φ k p Λ`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.2, p. 237; Proposition 9.3 and the definition of H_{K,p}, pp. 219-220

import Mathlib
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

namespace FoundationsML.MultiClass

theorem proj1_kernel_class_eq_ball {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (k : ℕ) (hk : 0 < k) (p Λ : ℝ) (hp : 1 ≤ p) :
    Proj1 (KernelHypothesisClass Φ k p Λ) =
      {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)} := by sorry

end FoundationsML.MultiClass
