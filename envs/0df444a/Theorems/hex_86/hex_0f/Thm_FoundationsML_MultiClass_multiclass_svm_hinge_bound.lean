-- Prove2me | Theorems.hex_86.hex_0f.Thm_FoundationsML_MultiClass_multiclass_svm_hinge_bound
-- name    : FoundationsML.MultiClass.multiclass_svm_hinge_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:14:32.428137+00:00
-- url     : https://prove2.me/theorems/860f5ba5-67fa-46bf-9d0d-85a6604862cc
-- title:
--   Multi-class SVM guarantee (9.12): hinge-loss margin bound
-- statement:
--   This is the generalization guarantee (9.12) behind the multi-class SVM algorithm.
--
--   Let $K:\mathcal X\times\mathcal X\to\mathbb R$ be a PDS kernel with feature map $\Phi:\mathcal X\to\mathbb H$, and assume $K(x,x)\le r^2$ for all $x$. Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, $\Lambda>0$, and
--   $$
--   H_{K,2}=\Bigl\{(x,y)\mapsto w_y\cdot\Phi(x):\ \textstyle\sum_{l=1}^k\|w_l\|^2\le\Lambda^2\Bigr\}.
--   $$
--   Let $f:\mathcal X\to\mathcal Y$ be a measurable target labeling, with the scores $x\mapsto w\cdot\Phi(x)$ measurable, and $m\ge1$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over an i.i.d. sample $S=(x_1,\dots,x_m)\sim D^m$, every $h\in H_{K,2}$ satisfies
--   $$
--   R(h)\le\frac1m\sum_{i=1}^m\xi_i+4k\sqrt{\frac{r^2\Lambda^2}{m}}+\sqrt{\frac{\log\frac1\delta}{2m}},
--   \qquad
--   \xi_i=\max\Bigl(1-\bigl[h(x_i,y_i)-\max_{y'\ne y_i}h(x_i,y')\bigr],\,0\Bigr),
--   $$
--   where $y_i=f(x_i)$.
--
--   The slack $\xi_i$ is the multi-class hinge loss of $h$ at $(x_i,y_i)$. The multi-class SVM algorithm minimizes the right-hand side: it trades the sum of the slacks against $\sum_l\|w_l\|^2$.
--
--   **Formalization Note** The margin $h(x,y)-\max_{y'\ne y}h(x,y')$ is `MarginFunction h x y`, and $H_{K,2}$ is `KernelHypothesisClass Φ k 2 Λ`, whose constraint $\|W\|_{\mathbb H,2}\le\Lambda$ is equivalent to $\sum_l\|w_l\|^2\le\Lambda^2$. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.1, inequality (9.12), p. 221, derived from Corollary 9.4 (9.11), p. 220

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_c1.hex_15.Def_FoundationsML_MultiClass_IsPDS
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

open MeasureTheory

namespace FoundationsML.MultiClass

theorem multiclass_svm_hinge_bound
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (K : X → X → ℝ) (Φ : X → Hb) (hK : IsPDS K)
    (hΦ : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 < r) (hrK : ∀ x, K x x ≤ r ^ 2)
    (k : ℕ) (hk2 : 2 ≤ k) (Λ : ℝ) (hΛ : 0 < Λ)
    (f : X → Fin k) (hf : Measurable f) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ KernelHypothesisClass Φ k 2 Λ, GeneralizationError D f h ≤
        (1 / (m : ℝ)) * ∑ i, max (1 - MarginFunction h (S i) (f (S i))) 0 +
          4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / m) +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
