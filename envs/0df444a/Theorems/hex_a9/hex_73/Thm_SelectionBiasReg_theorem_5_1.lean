-- Prove2me | Theorems.hex_a9.hex_73.Thm_SelectionBiasReg_theorem_5_1
-- name    : SelectionBiasReg.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:38.599743+00:00
-- url     : https://prove2.me/theorems/a973728c-3135-5314-be6e-f0cecf189c89
-- title:
--   Theorem 5.1 — $f^\star$ identifiable while $s^\star$ is not (corrected: nonempty feature space)
-- statement:
--   For every nonempty measurable feature space $\mathcal X$ there exist component classes $(F,S,D,Q)$ such that $\Theta_0=F\times S\times D\times Q$ satisfies Condition 1, while the selection function $s^\star\in S$ is not identifiable from censored distributions realizable with respect to $\Theta_0$.
--
--   Differences from the source:
--   - correction: any (fixed) measurable feature space $\mathcal X$ → nonempty $\mathcal X$; reason: for $\mathcal X=\emptyset$ there is no covariate law, every Cartesian class is empty and every selector is vacuously identifiable, so the claim is false there; that is the only excluded case
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.1, p. 25

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.1 (Identifying `f⋆` without Identifiability of `s⋆`)** (Kher, Lee, Mehrotra and
Zampetakis, arXiv:2609.38608v1, Theorem 5.1, p. 25, restated p. 56; corrected: nonempty feature
space). There exist component classes `(F, S, D, Q)` such that the Cartesian-product class
`Θ₀ := F × S × D × Q` satisfies Condition 1 and the selection function `s⋆ ∈ S` is not identifiable
from censored distributions realizable with respect to `Θ₀`.

**Formalization Note.** Stated for every fixed measurable feature space `X` (Definition 4 fixes
`X`) that is nonempty: for `X = ∅` there is no probability measure on `X`, so every Cartesian class
has no tuple and every selector is vacuously identifiable — the claim fails there, which is the
excluded case. The classes satisfy the standing assumptions of Definition 4 (measurable regressors,
measurable `[0, 1]`-valued selectors, probability covariate laws, noise densities). -/
theorem theorem_5_1 (X : Type*) [MeasurableSpace X] [Nonempty X] :
    ∃ (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X)) (Q : Set (ℝ → ℝ)),
      ClassesWF F S D Q ∧ Condition1 (cartesian F S D Q) ∧ ¬ SelectorIdentifiable F S D Q := by sorry

end SelectionBiasReg
