-- Prove2me | Theorems.hex_7d.hex_1e.Thm_FoundationsML_ModelSelection_single_hypothesis_two_sided
-- name    : FoundationsML.ModelSelection.single_hypothesis_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:45:33.750203+00:00
-- url     : https://prove2.me/theorems/7d1e7f0b-5de6-5a64-a66b-8bc131210611
-- title:
--   Two-sided Hoeffding bound for a fixed binary hypothesis
-- statement:
--   Two-sided concentration of the empirical error of a single fixed hypothesis (Hoeffding's inequality).
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target and $h:X\to\{-1,+1\}$ a fixed measurable hypothesis. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S(h)$ be the empirical error and $R(h)$ the generalization error. Then for every $\delta\in(0,1)$ the event
--   $$\Big\{S:\ \big|\widehat R_S(h)-R(h)\big|\le\sqrt{\frac{\log(2/\delta)}{2m}}\Big\}$$
--   is measurable and has probability at least $1-\delta$.
--
--   This is the generalization bound for a single hypothesis (Corollary 2.11 of the source). In the proof of Theorem 4.4 (cross-validation versus SRM) it is applied on the validation sample to each ERM candidate $h_{S_1,k}$ separately, at confidence levels weighted by $1/k^2$.
--
--   **Formalization Note.** Errors are expressed through the platform definitions `GeneralizationError` and `EmpiricalError`; $\log$ is the natural logarithm.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Corollary 2.11 (p. 21); applied in the proof of Theorem 4.4, Section 4.4, pp. 69-70

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided Hoeffding bound for a single fixed binary hypothesis (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Corollary 2.11; used for each
candidate on the validation sample in the proof of Theorem 4.4, p. 70). -/
theorem single_hypothesis_two_sided {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) (hmeas : Measurable h)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | |EmpiricalError S c h - GeneralizationError D c h| ≤
        Real.sqrt (Real.log (2 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        |EmpiricalError S c h - GeneralizationError D c h| ≤
        Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
