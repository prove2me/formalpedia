-- Prove2me | Theorems.hex_55.hex_4f.Thm_FoundationsML_ModelSelection_erm_consistency_vanishing_rademacher
-- name    : FoundationsML.ModelSelection.erm_consistency_vanishing_rademacher
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:37.854533+00:00
-- url     : https://prove2.me/theorems/554f47e1-ca37-5b19-8859-a7af65033028
-- title:
--   Consistency of ERM: $R(h^{\rm ERM}_S)-\inf_HR\to0$ in probability when $\mathfrak R_m(H)\to0$
-- statement:
--   The estimation error of empirical risk minimization tends to zero in probability when the Rademacher complexity vanishes (Section 4.2).
--
--   Let $D$ be a distribution on $\mathcal X$, $c:\mathcal X\to\{-1,+1\}$ a measurable target, and $H$ a nonempty class of measurable $\{-1,+1\}$-valued hypotheses. Assume $H$ is pointwise separable: some countable $H_0\subseteq H$ approximates every $h\in H$ pointwise. For each sample size $m$ let $h^{\rm ERM}_S\in H$ minimize the empirical error $\widehat R_S$ over $H$. If
--   $$\mathfrak R_m(H)\xrightarrow[m\to\infty]{}0,$$
--   for instance if $H$ has finite VC-dimension, then for all $\varepsilon,\delta>0$ there is $M$ such that for all $m\ge M$
--   $$\Pr_{S\sim D^m}\Big[R(h^{\rm ERM}_S)-\inf_{h\in H}R(h)\le\varepsilon\Big]\ge1-\delta .$$
--
--   This formalizes the remark after Proposition 4.1: "when $H$ admits a favorable Rademacher complexity, for example a finite VC-dimension, for a sufficiently large sample, with high probability, the estimation error is guaranteed to be small".
--
--   **Formalization Note** The probability is the outer measure of the event, as in `erm_estimation_error_high_probability`, from which this result follows.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Proposition 4.1 and the remark after (4.3) (p. 63)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory Filter Topology

namespace FoundationsML.ModelSelection

/-- Consistency of ERM within `H` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Proposition 4.1 and the discussion after (4.3), p. 63): if
`R_m(H) → 0`, the estimation error `R(h_S^ERM) − inf_{h ∈ H} R(h)` converges to `0` in probability. -/
theorem erm_consistency_vanishing_rademacher {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (erm : ∀ m : ℕ, (Fin m → X) → (X → ℝ)) (herm_mem : ∀ m S, erm m S ∈ H)
    (herm_min : ∀ m S, ∀ h ∈ H, EmpiricalError S c (erm m S) ≤ EmpiricalError S c h)
    (hRad : Tendsto (fun m : ℕ => RademacherComplexity D H m) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M,
      1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c (erm m S) - sInf (GeneralizationError D c '' H) ≤ ε}).toReal := by sorry

end FoundationsML.ModelSelection
