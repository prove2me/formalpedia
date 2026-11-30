-- Prove2me | Theorems.hex_a2.hex_c9.Thm_FoundationsML_ModelSelection_srm_per_class_event_pointwise_separable
-- name    : FoundationsML.ModelSelection.srm_per_class_event_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:06.983661+00:00
-- url     : https://prove2.me/theorems/a2c92720-eec5-59ca-bb60-8ae608da988a
-- title:
--   SRM per-class failure probability $\le e^{-m\varepsilon^2/2}/k^2$ (Eq. 4.5 summands)
-- statement:
--   The per-class failure probability in the union bound of the SRM guarantee.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $H$ be a nonempty pointwise-separable set of measurable $\{-1,+1\}$-valued hypotheses. Pointwise separable means there is a countable $H_0\subseteq H$ such that every $h\in H$ is a pointwise limit of a sequence in $H_0$. Let $m\ge1$, $k\ge1$ and $\varepsilon>0$. Then the event
--   $$A_k=\Big\{S:\ \forall h\in H,\ R(h)\le\widehat R_S(h)+\mathfrak R_m(H)+\frac\varepsilon2+\sqrt{\frac{\log k}{m}}\Big\}$$
--   is measurable, and
--   $$\Pr_{S\sim D^m}\big[A_k^{\mathrm c}\big]\le\frac{e^{-m\varepsilon^2/2}}{k^2}.$$
--
--   These are the summands of Eq. (4.5) in the proof of Theorem 4.2, with $H=H_k$. Summing over $k\ge1$ (see `weighted_union_bound_inverse_square`) bounds the probability that some class violates its penalized uniform deviation bound by $2e^{-m\varepsilon^2/2}$.
--
--   **Formalization Note.** The Rademacher bound for $H$ is `binary_uniform_deviation_pointwise`, applied at confidence $\delta_k=e^{-2m(\varepsilon/2+\sqrt{\log k/m})^2}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, Eq. (4.5)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The per-class event in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 67, the summands of Eq. (4.5)): for a
pointwise-separable binary class `H` and an index `k ≥ 1`, the uniform deviation at accuracy
`ε/2 + sqrt(log k / m)` fails with probability at most `exp(-m ε²/2) / k²`. -/
theorem srm_per_class_event_pointwise_separable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2) := by sorry

end FoundationsML.ModelSelection
