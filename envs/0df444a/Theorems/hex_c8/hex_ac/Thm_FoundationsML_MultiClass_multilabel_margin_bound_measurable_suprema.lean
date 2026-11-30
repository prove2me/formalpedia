-- Prove2me | Theorems.hex_c8.hex_ac.Thm_FoundationsML_MultiClass_multilabel_margin_bound_measurable_suprema
-- name    : FoundationsML.MultiClass.multilabel_margin_bound_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:28.50445+00:00
-- url     : https://prove2.me/theorems/c8ac33f0-14db-4d90-ae9c-e81f1625af74
-- title:
--   Multi-label margin bound (Exercise 9.1)
-- statement:
--   This answers Exercise 9.1: a margin-based learning bound for the multi-label case, derived with the techniques of the proof of Theorem 9.2. As in the book, suprema over function classes are assumed measurable (footnote 3, p. 30).
--
--   **Setting.**
--
--   1. *Labels and target.* $\mathcal Y=\{-1,+1\}^k$ with $k\ge1$, and $f:\mathcal X\to\{-1,+1\}^k$ is a target labeling whose components $x\mapsto f(x)_l$ are measurable.
--   2. *Hypotheses.* $H\subseteq\mathbb R^{\mathcal X\times[k]}$ is a bounded family of scoring functions with measurable sections. Label $l$ is predicted by the sign of $h(x,l)$.
--   3. *Margin.* $\rho>0$ is fixed, and $m\ge1$.
--   4. *Hamming error.* $R_{\mathrm{Ham}}(h)=\mathbb E_{x\sim D}\bigl[\frac1k\sum_{l=1}^k1_{f(x)_l\,h(x,l)\le0}\bigr]$.
--   5. *Empirical multi-label margin loss.* $\widehat R_{S,\rho}(h)=\frac1m\sum_{i=1}^m L_h(x_i)$, where $L_h(x)=\frac1k\sum_{l=1}^k\Phi_\rho\bigl(f(x)_l\,h(x,l)\bigr)$.
--   6. *Measurability.* $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$ is measurable, and so are the three suprema over $h\in H$ used in the proof of Theorem 3.3 for the loss class $\{L_h\}$: the uniform deviation, the ghost-sample supremum, and the per-sign Rademacher suprema.
--
--   **Statement.** For any $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, every $h\in H$ satisfies
--   $$
--   R_{\mathrm{Ham}}(h)\le\widehat R_{S,\rho}(h)+\frac2\rho\,\mathfrak R_m(\Pi_1(H))+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   Unlike the $\frac{4k}{\rho}$ of Theorem 9.2, the complexity term has no dependence on the number of labels $k$. The Hamming loss averages the per-label losses, and each label contributes a $\frac1\rho$-Lipschitz loss of a function in $\Pi_1(H)=\{h(\cdot,l)\}$.
--
--   **Formalization Note** Labels $\pm1$ are encoded as `Bool` via `if f x l then 1 else -1`. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.1, p. 237, following the proof of Theorem 9.2, pp. 217-219; Theorem 3.3, p. 31; Lemma 5.7, p. 93; measurability per footnote 3, p. 30

import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open MeasureTheory

namespace FoundationsML.MultiClass

theorem multilabel_margin_bound_measurable_suprema
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 1 ≤ k) (f : X → Fin k → Bool) (hf : ∀ l, Measurable (fun x => f x l))
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ l : Fin k, Measurable (fun x => h (x, l)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, (1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l)) ∂D) -
      (1 / (m : ℝ)) * ∑ i, (1 / (k : ℝ)) * ∑ l,
        MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l))) '' H)))
    (hghost : Measurable (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i,
        ((1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (Z.2 i) l then (1 : ℝ) else -1) * h (Z.2 i, l)) -
         (1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (Z.1 i) l then (1 : ℝ) else -1) * h (Z.1 i, l))))
        '' H)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l))))
        '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H,
        (∫ x, (1 / (k : ℝ)) * ∑ l, (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
          then (1 : ℝ) else 0) ∂D) ≤
        (1 / (m : ℝ)) * ∑ i, (1 / (k : ℝ)) * ∑ l,
          MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l)) +
        (2 / ρ) * RademacherComplexity D (Proj1 H) m +
        Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
