-- Prove2me | Theorems.hex_d1.hex_c4.Thm_FoundationsML_MultiClass_conditional_error_finite_class_two_sided_deviation
-- name    : FoundationsML.MultiClass.conditional_error_finite_class_two_sided_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:20.163252+00:00
-- url     : https://prove2.me/theorems/d1c4a0cb-d1b0-5c4f-8139-add8811ceebb
-- title:
--   Local uniform convergence of conditional error estimates for finite classes, two-sided (Kearns–Mansour 1998, Lemma 1, corrected constant)
-- statement:
--   This is a corrected version of Lemma 1 (local uniform convergence for finite classes) of Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998).
--
--   Let $S=(Z_1,\dots,Z_m)$ be a sample of independent random examples with common distribution $D$ on $\mathcal Z$. Let $C$ be a finite class of measurable **conditioning events** $c\subseteq\mathcal Z$ and $H$ a finite class of hypotheses, each $h$ given by its measurable error set $E_h$ (the examples on which $h$ disagrees with the target). For $c\in C$ and $h\in H$ write
--   $$
--   m_c=\bigl|\{i:Z_i\in c\}\bigr|,\qquad \epsilon_c(h)=\frac{D(c\cap E_h)}{D(c)},\qquad \hat\epsilon_c(h)=\frac{|\{i:Z_i\in c\cap E_h\}|}{m_c},
--   $$
--   so $\epsilon_c(h)$ is the error of $h$ under $D$ conditioned on $c$, and $\hat\epsilon_c(h)$ its observed error on the subsample $S_c$ falling in $c$.
--
--   **Lemma.** For every $\delta\in(0,1]$,
--   $$
--   \Pr_S\left[\exists c\in C,\ h\in H:\ m_c>0\ \text{ and }\ |\epsilon_c(h)-\hat\epsilon_c(h)|>\sqrt{\frac{\ln|C|+\ln|H|+\ln(2/\delta)}{2m_c}}\right]\le\delta .
--   $$
--
--   The accuracy of each conditional estimate thus depends on the local sample size $m_c$, not on $m$. This is the tool behind the local pruning tests of the bottom-up algorithm, where $C$ is the class of paths to a node and $H$ the class of subtrees of a given size below it.
--
--   The source states the deviation as $\sqrt{(\log|C|+\log|H|+\log(1/\delta))/m_c}$, invoking a Chernoff bound $e^{-\alpha^2m_c}$ for the two-sided deviation. That bound fails for small $\alpha^2m_c$, and the printed lemma is false: see `conditional_error_finite_class_deviation_claim`. The version here uses the two-sided Hoeffding bound $2e^{-2\alpha^2m_c}$ instead.
--
--   **Formalization Note** Counts are written as sums of indicators. The failure event is not assumed measurable; its outer measure is bounded. When $D(c)=0$, Lean's convention $0/0=0$ applies, but the event $m_c>0$ then has probability zero.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 4, Lemma 1 and its proof, eqs. (5)-(9), pp. 8-9; the deviation sqrt((log|C|+log|H|+log(1/delta))/m_c) is replaced by sqrt((ln|C|+ln|H|+ln(2/delta))/(2 m_c)), which is what the two-sided Hoeffding bound and the union bound give

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem conditional_error_finite_class_two_sided_deviation {Ω 𝒵 𝒞 ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Fintype 𝒞] [Fintype ℋ]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D]
    (hD : ∀ i, P.map (Z i) = D)
    (cond : 𝒞 → Set 𝒵) (hcond : ∀ c, MeasurableSet (cond c))
    (err : ℋ → Set 𝒵) (herr : ∀ h, MeasurableSet (err h))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `m_c = ∑ᵢ 1[Zᵢ ∈ c]`, `ε̂_c(h) = |{i : Zᵢ ∈ c ∩ err h}| / m_c`, `ε_c(h) = D(c ∩ err h) / D(c)`
    P {ω | ∃ c h, 0 < ∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        Real.sqrt ((Real.log (Fintype.card 𝒞) + Real.log (Fintype.card ℋ) + Real.log (2 / δ)) /
          (2 * ∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        |D.real (cond c ∩ err h) / D.real (cond c) -
          (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) *
              (err h).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
            (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))|} ≤ ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
