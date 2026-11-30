-- Prove2me | Theorems.hex_6c.hex_b4.Thm_FoundationsML_ModelSelection_cv_selection_bound_fixed_candidates
-- name    : FoundationsML.ModelSelection.cv_selection_bound_fixed_candidates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:21.940102+00:00
-- url     : https://prove2.me/theorems/6cb4c0c7-2df3-4467-90e2-965c5a0a9861
-- title:
--   Cross-validation selection bound for fixed candidates (core of Theorem 4.4)
-- statement:
--   Cross-validation selection among a fixed countable family of candidates (the core of Theorem 4.4).
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(g_k)_{k\ge1}$ be a fixed sequence of measurable $\{-1,+1\}$-valued hypotheses (the candidates). For a validation sample $S\sim D^n$ with $n\ge1$, let $k^{CV}(S)\ge1$ be an index whose candidate has the least empirical error on $S$:
--   $$\widehat R_S(g_{k^{CV}(S)})\le\widehat R_S(g_k)\quad\text{for all }k\ge1.$$
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$, simultaneously for every $j\ge1$,
--   $$R\big(g_{k^{CV}(S)}\big)-R(g_j)\le2\sqrt{\frac{\log\max(k^{CV}(S),j)}{n}}+2\sqrt{\frac{\log(4/\delta)}{2n}}.$$
--
--   In Theorem 4.4 the candidates are the ERM solutions $g_k=h_{S_1,k}$ computed on the training sample $S_1$, and the validation sample $S_2$ has size $n=\alpha m$. Conditionally on $S_1$ they are fixed, and this lemma is exactly the statement of the theorem for each fixed $S_1$. Taking $j=k(h_{S_1}^{SRM})$, with $h^{SRM}_{S_1}=g_j$, gives the comparison with SRM. The selection rule $k^{CV}$ may depend on $S$ arbitrarily; no measurability of it is required.
--
--   **Formalization Note.** The probability is the outer measure of the event, since $k^{CV}$ is an arbitrary selection.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Theorem 4.4 and proof, pp. 69-70 (conditional on the training sample)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The validation-sample core of Theorem 4.4 (cross-validation vs SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, pp. 69-70), for fixed candidates:
if `kCV(S)` selects a candidate of least empirical error on the validation sample `S`, then with
probability at least `1 - δ`, for every `j ≥ 1`,
`R(g_{kCV}) - R(g_j) ≤ 2 sqrt(log max(kCV, j) / n) + 2 sqrt(log(4/δ)/(2n))`. -/
theorem cv_selection_bound_fixed_candidates {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (g : ℕ → (X → ℝ)) (hg : ∀ k, ∀ x, g k x = 1 ∨ g k x = -1) (hg_meas : ∀ k, Measurable (g k))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (kCV : (Fin n → X) → ℕ)
    (hkCV : ∀ S, 1 ≤ kCV S ∧ ∀ k, 1 ≤ k → EmpiricalError S c (g (kCV S)) ≤ EmpiricalError S c (g k)) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin n => D) {S : Fin n → X | ∀ j : ℕ, 1 ≤ j →
        GeneralizationError D c (g (kCV S)) - GeneralizationError D c (g j) ≤
          2 * Real.sqrt (Real.log (max (kCV S) j) / n) +
            2 * Real.sqrt (Real.log (4 / δ) / (2 * n))}).toReal := by sorry

end FoundationsML.ModelSelection
