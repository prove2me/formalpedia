-- Prove2me | Theorems.hex_b4.hex_ef.Thm_FoundationsML_MultiClass_uniform_deviation_lipschitz_cost_family
-- name    : FoundationsML.MultiClass.uniform_deviation_lipschitz_cost_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:39:12.050217+00:00
-- url     : https://prove2.me/theorems/b4ef1f01-9ca3-5de3-9cbf-ed1d744c4565
-- title:
--   Uniform deviation over countably many Lipschitz costs: $P\psi_k(f)\le P_n\psi_k(f)+2L_kR_n(\mathcal F)+\sqrt{\log(k+1)/n}+t/\sqrt n$ (KP Thm 1 proof)
-- statement:
--   This is the uniform deviation inequality at the core of the proof of Theorem 1 of Koltchinskii and Panchenko. With high probability, the true mean of every cost $\psi_k\circ f$ is bounded by its empirical mean plus a complexity term and a penalty, simultaneously for all $f$ in the class and all costs $\psi_k$ in a countable family.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and $R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}|n^{-1}\sum_i\varepsilon_if(X_i)|$ its Rademacher complexity. Let $(\psi_k)_{k\ge0}$ be functions $\mathbb R\to[0,1]$, each Lipschitz with constant $L_k$. Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal F,\ \exists k\ge0:\ P\psi_k(f)>P_n\psi_k(f)+2L_kR_n(\mathcal F)+\sqrt{\frac{\log(k+1)}n}+\frac t{\sqrt n}\Big\}\le2e^{-2t^2}.
--   $$
--
--   Applied to $1-\psi_k$, which also takes values in $[0,1]$ and is $L_k$-Lipschitz, the same bound controls the reverse deviation $P_n\psi_k(f)-P\psi_k(f)$. The two directions are the basic tools behind the margin bounds of Theorems 1–4 of the paper, where $\psi_k$ is a margin cost at the dyadic scale $2^{-k}$.
--
--   **Formalization Note** The class is a countable indexed family $(F_j)_{j\in\iota}$ of measurable, uniformly bounded functions, so all suprema are measurable. The expectation over signs is an average over the $2^n$ sign vectors, and the supremum is `⨆ j`. The outer probability is the product measure $P^n$ of the event, with no measurability assumed. The complexity term $2L_kR_n$ is what the proof produces; the paper's statement of Theorem 1 uses the weaker $4L_kR_n$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, proof of Theorem 1, pp. 6-7 (arXiv version): bounded-difference inequality, symmetrization, contraction (Ledoux-Talagrand Thm 4.12) and union bound over phi_k; countable uniformly bounded classes

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem uniform_deviation_lipschitz_cost_family {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (ψ : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hψ01 : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1)
    (hψlip : ∀ k x y, |ψ k x - ψ k y| ≤ L k * |x - y|)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j k, (∫ z, ψ k (F j z) ∂P) >
        (1 / (n : ℝ)) * ∑ i, ψ k (F j (X i)) + 2 * L k * Rn +
          Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
