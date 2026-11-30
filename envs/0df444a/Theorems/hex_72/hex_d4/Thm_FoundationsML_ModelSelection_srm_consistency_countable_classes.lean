-- Prove2me | Theorems.hex_72.hex_d4.Thm_FoundationsML_ModelSelection_srm_consistency_countable_classes
-- name    : FoundationsML.ModelSelection.srm_consistency_countable_classes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:00:12.973949+00:00
-- url     : https://prove2.me/theorems/72d4d429-1630-569c-81d3-3dd02d454c60
-- title:
--   Consistency of SRM: $R(h^{\rm SRM}_S)\to\inf_{h\in\bigcup_kH_k}R(h)$ in probability
-- statement:
--   Structural risk minimization is consistent: its error converges in probability to the best error achievable in $H=\bigcup_k H_k$.
--
--   Let $D$ be a distribution on $\mathcal X$, $c:\mathcal X\to\{-1,+1\}$ a measurable target, and $(H_k)_{k\ge1}$ nested countable classes of measurable $\{-1,+1\}$-valued hypotheses whose empirical Rademacher complexities are measurable. For each sample size $m$ let $h^{\rm SRM}_{S}$ be an SRM solution: for every sample $S$ of size $m$ it minimizes
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}$$
--   over pairs $(k,h)$, evaluated at the least index $k(h)$ of $h$. Assume that for each fixed $k$ the Rademacher complexity vanishes, $\mathfrak R_m(H_k)\to0$ as $m\to\infty$ (e.g. if $H_k$ has finite VC-dimension). Then for all $\varepsilon,\delta>0$ there is $M$ such that for all $m\ge M$
--   $$\Pr_{S\sim D^m}\Big[R(h^{\rm SRM}_S)\le\inf_{h\in H}R(h)+\varepsilon\Big]\ge1-\delta .$$
--
--   This makes precise the remark after (4.6) that SRM performs nearly as well as an oracle that knows the index of a best-in-class hypothesis. In particular, if $H$ is rich enough that $\inf_{h\in H}R(h)$ equals the Bayes error, SRM is universally consistent.
--
--   **Formalization Note** As in `srm_learning_guarantee_countable`, the probability is the outer measure of the event. The classes are countable so that the guarantee of Theorem 4.2 is available.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.2 (p. 66) and discussion of (4.6) (p. 67)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory Filter Topology

namespace FoundationsML.ModelSelection

/-- Consistency of SRM (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Theorem 4.2 and the discussion of (4.6), pp. 66–67): for countable nested binary
classes with `R_m(H_k) → 0` for each fixed `k`, the error of the SRM solution converges in
probability to the best error `inf_{h ∈ ⋃_k H_k} R(h)` as the sample size `m → ∞`. -/
theorem srm_consistency_countable_classes {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hHk_sup : ∀ (m : ℕ) (k : ℕ), 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hcount : ∀ k, 1 ≤ k → (Hk k).Countable)
    (hSRM : ∀ m : ℕ, (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ m S, ∃ k, 1 ≤ k ∧ hSRM m S ∈ Hk k)
    (hSRM_min : ∀ m S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM m S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM m S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM m S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (hRad : ∀ k, 1 ≤ k → Tendsto (fun m : ℕ => RademacherComplexity D (Hk k) m) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M,
      1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S : Fin m → X | GeneralizationError D c (hSRM m S) ≤
          sInf (GeneralizationError D c '' (⋃ k ≥ 1, Hk k)) + ε}).toReal := by sorry

end FoundationsML.ModelSelection
