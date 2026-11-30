-- Prove2me | Theorems.hex_61.hex_a5.Thm_FoundationsML_MultiClass_multiclass_kernel_lp_hinge_bound
-- name    : FoundationsML.MultiClass.multiclass_kernel_lp_hinge_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:46:23.422934+00:00
-- url     : https://prove2.me/theorems/61a5c613-e54e-4115-aa0d-873e8b77bcf9
-- title:
--   Multi-class kernel hinge bound for $L_p$-constrained hypotheses $H_{K,p}$ (Exercise 9.2)
-- statement:
--   This is the learning guarantee behind the multi-class kernel algorithms with $L_p$-constrained hypotheses of Exercise 9.2. It is the analogue of (9.12) for an arbitrary group norm $p\ge1$ and margin $\rho>0$, obtained from Corollary 9.4 in the way (9.12) is obtained for $p=2$.
--
--   Let $K$ be a PDS kernel with feature map $\Phi:\mathcal X\to\mathbb H$ and $K(x,x)\le r^2$. Let $k\ge2$, $p\ge1$, $\Lambda>0$, $\rho>0$, $\delta\in(0,1)$, and let
--   $$
--   H_{K,p}=\Big\{(x,y)\mapsto w_y\cdot\Phi(x):\ W=(w_1,\dots,w_k),\ \|W\|_{\mathbb H,p}=\Big(\sum_{l=1}^k\|w_l\|^p\Big)^{1/p}\le\Lambda\Big\}.
--   $$
--   Then, with probability at least $1-\delta$ over an i.i.d. sample $S$ of size $m$, for all $h\in H_{K,p}$,
--   $$
--   R(h)\le\frac1m\sum_{i=1}^m\max\Big(1-\frac{\rho_h(x_i,y_i)}{\rho},\,0\Big)+4k\sqrt{\frac{r^2\Lambda^2/\rho^2}{m}}+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   The first term is the average multi-class hinge loss at margin $\rho$, i.e. the average slack $\xi_i$. Minimizing the right-hand side over $W$ with $\|W\|_{\mathbb H,p}\le\Lambda$ leads to the multi-class SVM-type algorithms constrained by an $L_p$ group norm that the exercise asks for.
--
--   **Formalization Note** Same setting and definitions as `FoundationsML.MultiClass.margin_bound_kernel_multiclass_v2` (Corollary 9.4). The probability is stated with `Measure.pi` and `toReal`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.2 (p. 237), Corollary 9.4 (eq. 9.11, p. 220) and (9.12) (p. 221)

import Mathlib
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_c1.hex_15.Def_FoundationsML_MultiClass_IsPDS
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

open MeasureTheory

namespace FoundationsML.MultiClass

theorem multiclass_kernel_lp_hinge_bound
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (K : X → X → ℝ) (Φ : X → Hb) (hK : IsPDS K)
    (hΦ : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 < r) (hrK : ∀ x, K x x ≤ r ^ 2)
    (k : ℕ) (hk2 : 2 ≤ k) (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (f : X → Fin k) (hf : Measurable f) (m : ℕ) (hm : 0 < m)
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ KernelHypothesisClass Φ k p Λ, GeneralizationError D f h ≤
        (1 / (m : ℝ)) * ∑ i, max (1 - MarginFunction h (S i) (f (S i)) / ρ) 0 +
          4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / ρ ^ 2 / m) +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
