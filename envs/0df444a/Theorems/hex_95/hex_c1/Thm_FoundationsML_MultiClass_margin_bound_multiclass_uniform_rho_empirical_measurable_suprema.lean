-- Prove2me | Theorems.hex_95.hex_c1.Thm_FoundationsML_MultiClass_margin_bound_multiclass_uniform_rho_empirical_measurable_suprema
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_uniform_rho_empirical_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:37.462594+00:00
-- url     : https://prove2.me/theorems/95c1f4de-556b-5a12-8bc2-203ba71021c3
-- title:
--   Data-dependent multi-class margin bound uniform over $\rho\in(0,r]$
-- statement:
--   This is the data-dependent, margin-uniform multi-class margin bound: the empirical-complexity counterpart of the remark after Theorem 9.2, in the form of Theorem 5.9 (5.42). It holds under the book's standing assumption that suprema over function classes are measurable.
--
--   Let $D$ be a distribution on $\mathcal X$, $f:\mathcal X\to\mathcal Y=\{1,\dots,k\}$ ($k\ge2$) a measurable target labeling, and $H\subseteq\mathbb R^{\mathcal X\times\mathcal Y}$ a bounded hypothesis set with measurable sections $h(\cdot,y)$. Let $m\ge1$ and fix $r>0$. For every $\rho\in(0,r]$, with $L^\rho_h(x)=\Phi_\rho(\rho_h(x,f(x)))$, assume the following suprema over $h\in H$ are measurable functions of the samples:
--
--   1. $S\mapsto\sup_{h}\bigl(\mathbb E_D[L^\rho_h]-\widehat R_{S,\rho}(h)\bigr)$;
--   2. $(S,S')\mapsto\sup_h\frac1m\sum_i\bigl(L^\rho_h(x_i')-L^\rho_h(x_i)\bigr)$;
--   3. for each $\sigma\in\{\pm1\}^m$, $S\mapsto\sup_h\frac1m\sum_i\sigma_iL^\rho_h(x_i)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, the following holds simultaneously for all $h\in H$ and all $\rho\in(0,r]$:
--   $$
--   R(h)\le\widehat R_{S,\rho}(h)+\frac{8k}{\rho}\,\widehat{\mathfrak R}_S(\Pi_1(H))+3\sqrt{\frac{\log\log_2\frac{2r}{\rho}}{m}}+3\sqrt{\frac{\log\frac4\delta}{2m}} .
--   $$
--
--   The book proves the first statement of Theorem 5.9 and says "the second statement can be proven in a similar way". The similar argument applies the empirical bound (Theorem 3.3 (3.4)) at the dyadic margins $\rho_j=r/2^j$ with confidence $\delta/(2j^2)$. It produces a factor $3$ on the $\log\log$ term as well, so the constant here is $3$ rather than the $1$ printed in (5.42). The right-hand side can be computed from the sample, and $\rho$ can be chosen after seeing it.
--
--   **Formalization Note** $\log_2$ is `Real.logb 2`. The measurability hypotheses are required only for $\rho\in(0,r]$. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), remark after Theorem 9.2, p. 219; Theorem 5.9 (5.42) and its proof, pp. 95-96; Theorem 3.3 (3.4), p. 31; measurability per footnote 3, p. 30

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem margin_bound_multiclass_uniform_rho_empirical_measurable_suprema
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (r : ℝ) (hr : 0 < r)
    (hΦ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun Z : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, ∀ ρ ∈ Set.Ioc (0 : ℝ) r, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (8 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S +
          3 * Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          3 * Real.sqrt (Real.log (4 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
