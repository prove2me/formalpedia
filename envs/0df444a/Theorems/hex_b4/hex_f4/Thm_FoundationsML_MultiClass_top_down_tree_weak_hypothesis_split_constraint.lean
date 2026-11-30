-- Prove2me | Theorems.hex_b4.hex_f4.Thm_FoundationsML_MultiClass_top_down_tree_weak_hypothesis_split_constraint
-- name    : FoundationsML.MultiClass.top_down_tree_weak_hypothesis_split_constraint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:29:20.376686+00:00
-- url     : https://prove2.me/theorems/b4f42b92-b119-506f-8a95-836164c8ae32
-- title:
--   Weak hypothesis at a leaf forces $\tau(1-\tau)\delta\ge 2\gamma q(1-q)$ (Kearns–Mansour, Lemma 2)
-- statement:
--   This is the step of the Kearns–Mansour analysis of top-down decision-tree learning where the Weak Hypothesis Assumption is used (Kearns–Mansour, Lemma 2), stated with the exact constant that its proof gives.
--
--   Let $P_\ell$ be a probability distribution on the inputs reaching a leaf $\ell$. Let $f$ be the Boolean target and $h$ the Boolean split function placed at $\ell$, given by measurable sets $F=\{f=1\}$ and $H=\{h=1\}$. Put
--
--   $$
--   q=\Pr_{P_\ell}[f=1],\qquad \tau=\Pr_{P_\ell}[h=1],\qquad r=\Pr_{P_\ell}[f=1\mid h=1],\qquad p=\Pr_{P_\ell}[f=1\mid h=0],
--   $$
--
--   and $\delta=r-p$. Assume $0<q<1$, and let $P'_\ell$ be the *balanced* distribution $P'_\ell(x)=P_\ell(x)/(2q)$ if $f(x)=1$ and $P'_\ell(x)=P_\ell(x)/(2(1-q))$ if $f(x)=0$. If
--
--   $$
--   \Pr_{P'_\ell}[h(x)\neq f(x)]\le \tfrac12-\gamma ,
--   $$
--
--   i.e. $h$ witnesses the Weak Hypothesis Assumption for $P'_\ell$, then:
--
--   1. if $0<\tau<1$, then $q=(1-\tau)p+\tau r$;
--   2. $\tau(1-\tau)\,\delta\ \ge\ 2\gamma\,q(1-q)$;
--   3. in particular, if $\gamma\ge0$, then $\tau(1-\tau)\,\delta\ge\gamma\,q(1-q)$, which is the form stated in the source.
--
--   The lemma rules out the two situations in which a split cannot reduce a concave splitting criterion: a vanishing gap $\delta$ between the children, and a degenerate split with $\tau$ near $0$ or $1$. It is the only place in the boosting analysis of CART- and C4.5-style algorithms where the weak learning hypothesis enters.
--
--   **Formalization Note** $P_\ell$ is an arbitrary probability measure $\mu$. Conditional probabilities are written as ratios $\mu(F\cap H)/\tau$ and $\mu(F\cap H^{\mathrm c})/(1-\tau)$; when $\tau\in\{0,1\}$ Lean's convention $x/0=0$ applies, and items 2 and 3 still hold. The balanced distribution is the measure $\frac1{2q}\,\mu|_F+\frac1{2(1-q)}\,\mu|_{F^{\mathrm c}}$.
-- source:
--   Kearns and Mansour, On the Boosting Ability of Top-Down Decision Tree Learning Algorithms, J. Comput. Syst. Sci. 58(1):109-128, 1999 (STOC 1996), https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, Section 5.1, p. 7, Lemma 2 and Eqs. (8)-(10); cited in Mohri-Rostamizadeh-Talwalkar, Foundations of Machine Learning, Chapter 9 notes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Set

theorem top_down_tree_weak_hypothesis_split_constraint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F H : Set Ω) (hF : MeasurableSet F) (hH : MeasurableSet H) (γ : ℝ) :
    let q : ℝ := μ.real F
    let τ : ℝ := μ.real H
    let r : ℝ := μ.real (F ∩ H) / τ
    let p : ℝ := μ.real (F ∩ Hᶜ) / (1 - τ)
    let δ : ℝ := r - p
    -- the balanced distribution: equal weight on positive and negative examples
    let P' : Measure Ω := ENNReal.ofReal (1 / (2 * q)) • μ.restrict F +
      ENNReal.ofReal (1 / (2 * (1 - q))) • μ.restrict Fᶜ
    0 < q → q < 1 → P'.real ((F ∩ Hᶜ) ∪ (Fᶜ ∩ H)) ≤ 1 / 2 - γ →
    (0 < τ → τ < 1 → q = (1 - τ) * p + τ * r) ∧
    2 * γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ ∧
    (0 ≤ γ → γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ) := by sorry

end FoundationsML.MultiClass
