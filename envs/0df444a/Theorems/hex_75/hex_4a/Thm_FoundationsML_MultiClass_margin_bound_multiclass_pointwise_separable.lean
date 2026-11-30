-- Prove2me | Theorems.hex_75.hex_4a.Thm_FoundationsML_MultiClass_margin_bound_multiclass_pointwise_separable
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:28:41.715961+00:00
-- url     : https://prove2.me/theorems/754aac96-0eba-4bea-b05c-ad680c986c40
-- title:
--   Multi-class margin bound (Theorem 9.2) for a pointwise-separable hypothesis set
-- statement:
--   Let $Y=\{1,\dots,k\}$ with $k\ge2$, let $D$ be a distribution on $X$ with a measurable labeling $f:X\to Y$, and let $H\subseteq\mathbb R^{X\times Y}$ be a uniformly bounded hypothesis set whose sections $x\mapsto h(x,y)$ are measurable. Assume that $H$ is **pointwise separable**: there is a countable $H_0\subseteq H$ such that every $h\in H$ is the pointwise limit of a sequence in $H_0$. Fix $\rho>0$, $m\ge1$ and $\delta\in(0,1)$. Then with probability at least $1-\delta$ over $S\sim D^m$, every $h\in H$ satisfies
--
--   $$
--   R(h)\;\le\;\widehat R_{S,\rho}(h)+\frac{4k}{\rho}\,\mathfrak R_m\big(\Pi_1(H)\big)+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   Here $R(h)=\Pr_x[\rho_h(x,f(x))\le0]$ is the generalization error, $\widehat R_{S,\rho}(h)$ the empirical $\rho$-margin loss, and $\mathfrak R_m(\Pi_1(H))$ the Rademacher complexity of $\Pi_1(H)=\{x\mapsto h(x,y):h\in H,y\in Y\}$.
--
--   This is Theorem 9.2 with the separability condition that makes the book's standing measurability assumption (footnote 2, p. 10) hold for the uniform deviation $\sup_{h\in H}(R_\rho(h)-\widehat R_{S,\rho}(h))$. The formal statement `margin_bound_multiclass_v2` omits this assumption.
--
--   **Formalization Note** Identical to `margin_bound_multiclass_v2` except for the hypotheses `H0`, `hH0c`, `hH0H`, `hH0d` (a countable subfamily approximating every hypothesis pointwise by a sequence). This generalizes `margin_bound_multiclass_separable` (uniform approximation) and covers, e.g., threshold-type and indicator-valued hypotheses.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, Theorem 9.2, p. 217 (PDF p. 234), eq. (9.10), with the standing measurability assumption of footnote 2 on p. 10 made explicit as separability of H.

import Mathlib
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem margin_bound_multiclass_pointwise_separable
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (H0 : Set (X × Fin k → ℝ)) (hH0c : H0.Countable) (hH0H : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ u : ℕ → (X × Fin k → ℝ), (∀ n, u n ∈ H0) ∧
      ∀ z, Filter.Tendsto (fun n => u n z) Filter.atTop (nhds (h z)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
