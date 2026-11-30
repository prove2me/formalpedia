-- Prove2me | Theorems.hex_cf.hex_10.Thm_FoundationsML_MultiClass_kernel_class_mono
-- name    : FoundationsML.MultiClass.kernel_class_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:50.620979+00:00
-- url     : https://prove2.me/theorems/cf10bdc0-28d3-4822-82cd-0cd7362d255c
-- title:
--   $H_{K,p}\subseteq H_{K,q}$ for $1\le p\le q$ (Exercise 9.2)
-- statement:
--   The multi-class kernel hypothesis families $H_{K,p}$ are nested, increasing in $p$. This is the second half of the answer to Exercise 9.2.
--
--   Let $\Phi:\mathcal X\to\mathbb H$ be a feature map into a real inner product space, $k\in\mathbb N$, $\Lambda\in\mathbb R$, and $1\le p\le q$. With
--   $$
--   H_{K,p}=\{(x,y)\mapsto w_y\cdot\Phi(x):\ \|W\|_{\mathbb H,p}\le\Lambda\},\qquad\|W\|_{\mathbb H,p}=\Bigl(\sum_{l=1}^k\|w_l\|^p\Bigr)^{1/p},
--   $$
--   we have
--   $$
--   H_{K,p}\subseteq H_{K,q}.
--   $$
--
--   The inclusion follows from the monotonicity of finite $\ell_p$ norms: $\|W\|_{\mathbb H,q}\le\|W\|_{\mathbb H,p}$ for $p\le q$. Together with the fact that $\Pi_1(H_{K,p})$ does not depend on $p$ (`proj1_kernel_class_eq_ball`), the guarantee of Proposition 9.3 and Corollary 9.4 is identical for all $p\ge1$, while the family grows with $p$. The bound is thus most favorable, relative to the richness of the family, for large $p$.
--
--   **Formalization Note** $\|W\|_{\mathbb H,p}$ is `GroupNormLp p W` and $H_{K,p}$ is `KernelHypothesisClass Φ k p Λ`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.2, p. 237; definition of H_{K,p} and the group norm, p. 219

import Mathlib
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

namespace FoundationsML.MultiClass

theorem kernel_class_mono {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (k : ℕ) (p q Λ : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) :
    KernelHypothesisClass Φ k p Λ ⊆ KernelHypothesisClass Φ k q Λ := by sorry

end FoundationsML.MultiClass
