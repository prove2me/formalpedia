-- Prove2me | Theorems.hex_8e.hex_96.Thm_FoundationsML_ModelSelection_single_hypothesis_empirical_upper
-- name    : FoundationsML.ModelSelection.single_hypothesis_empirical_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:00:35.112862+00:00
-- url     : https://prove2.me/theorems/8e96977e-3c09-531f-bc78-bcd7c35a559e
-- title:
--   One-sided Hoeffding bound for a fixed binary hypothesis
-- statement:
--   One-sided concentration of the empirical error of a single fixed hypothesis (Hoeffding's inequality, in the form used in the proof of Theorem 4.2).
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target and $h:X\to\{-1,+1\}$ a fixed measurable hypothesis. Write $R(h)=\Pr_{x\sim D}[h(x)\ne c(x)]$ for its generalization error and $\widehat R_S(h)=\frac1m\,|\{i: h(x_i)\ne c(x_i)\}|$ for its empirical error on a sample $S=(x_1,\dots,x_m)\sim D^m$, $m\ge1$. Then for every $\delta\in(0,1)$ the event
--   $$\Big\{S:\ \widehat R_S(h)\le R(h)+\sqrt{\frac{\log(1/\delta)}{2m}}\Big\}$$
--   is measurable and has probability at least $1-\delta$.
--
--   In the proof of the SRM guarantee this controls the comparison hypothesis $h$ in the infimum: the training error of $h$ cannot be much larger than its true error, so the penalized objective minimized by $h_S^{SRM}$ is at most $R(h)$ plus the penalty plus a small deviation.
--
--   **Formalization Note.** Errors are expressed through the platform definitions `GeneralizationError` and `EmpiricalError`; $\log$ is the natural logarithm.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (Hoeffding step for a fixed h); Corollary 2.11 / Theorem D.2

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- One-sided Hoeffding bound for a single fixed hypothesis, as used for the infimum step in the
proof of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 67): with probability at least `1 - δ`, `R̂_S(h) ≤ R(h) + sqrt(log(1/δ)/(2m))`. -/
theorem single_hypothesis_empirical_upper {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) (hmeas : Measurable h)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
