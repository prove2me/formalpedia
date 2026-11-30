-- Prove2me | Theorems.hex_88.hex_0e.Thm_FoundationsML_ModelSelection_erm_excess_le_two_sup_deviation
-- name    : FoundationsML.ModelSelection.erm_excess_le_two_sup_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:56:14.162059+00:00
-- url     : https://prove2.me/theorems/880e4463-96c8-543e-9b5a-ee7ed4d05958
-- title:
--   $R(h^{ERM}_S)-\inf_{h\in H}R(h)\le2\sup_{h\in H}|R(h)-\widehat R_S(h)|$
-- statement:
--   The estimation error of ERM is at most twice the uniform deviation (proof of Proposition 4.1).
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c:X\to Y$ a target concept, $H$ a nonempty set of hypotheses $X\to Y$, and $S\in X^m$ a sample. Let $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$ and $\widehat R_S(h)=\frac1m\sum_{i=1}^m1_{h(x_i)\ne c(x_i)}$. If $h_S^{ERM}\in H$ minimizes $\widehat R_S$ over $H$, then
--   $$R(h_S^{ERM})-\inf_{h\in H}R(h)\le2\sup_{h\in H}\big|R(h)-\widehat R_S(h)\big|.$$
--
--   This is the pointwise inequality established in the proof of Proposition 4.1. Taking probabilities over $S$ immediately yields (4.3): the event $\{R(h_S^{ERM})-\inf_HR>\varepsilon\}$ is contained in $\{\sup_H|R-\widehat R_S|>\varepsilon/2\}$. It reduces the analysis of ERM's estimation error to a uniform deviation bound.
--
--   **Formalization Note.** The statement holds for every sample, with no probabilistic or measurability assumptions. The supremum is the real supremum $\bigsqcup_{h\in H}$; it is finite because all errors lie in $[0,1]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.2, proof of Proposition 4.1, pp. 62-63 (final displayed inequality)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The deterministic inequality in the proof of Proposition 4.1 (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 62): for every sample `S` and
every empirical risk minimizer `h_S` over a nonempty `H`,
`R(h_S) − inf_{h∈H} R(h) ≤ 2 sup_{h∈H} |R(h) − R̂_S(h)|`. -/
theorem erm_excess_le_two_sup_deviation {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (H : Set (X → Y)) (hH : H.Nonempty) (m : ℕ) (S : Fin m → X)
    (hS : X → Y) (hS_mem : hS ∈ H)
    (hS_min : ∀ h ∈ H, EmpiricalError S c hS ≤ EmpiricalError S c h) :
    GeneralizationError D c hS - sInf (GeneralizationError D c '' H) ≤
      2 * ⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| := by sorry

end FoundationsML.ModelSelection
