-- Prove2me | Theorems.hex_da.hex_1b.Thm_FoundationsML_ModelSelection_holdout_selection_fast_rate_oracle_inequality
-- name    : FoundationsML.ModelSelection.holdout_selection_fast_rate_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:49.275675+00:00
-- url     : https://prove2.me/theorems/da1b6130-aa54-5a4e-a99c-350bfade2a55
-- title:
--   Fast-rate oracle inequality for validation selection: $R(g_{\hat\jmath})\le R(g_j)+2\sqrt{2R(g_j)\log(2K/\delta)/m}+5\log(2K/\delta)/m$
-- statement:
--   Selecting the candidate with smallest validation error is competitive with the best candidate, at a price that is fast ($1/m$) when the best candidate has small error.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$ and $\widehat R_S(g)$ for the empirical error on $S$. Let $\hat\jmath(S)$ be any index minimizing the validation error, $\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)$ for all $j$. Then for every $\delta\in(0,1]$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$R(g_{\hat\jmath})\le R(g_j)+2\sqrt{\frac{2\,R(g_j)\log(2K/\delta)}{m}}+\frac{5\log(2K/\delta)}{m}.$$
--
--   In particular $R(g_{\hat\jmath})\le\min_j R(g_j)+O\big(\sqrt{R^\ast\log(K/\delta)/m}+\log(K/\delta)/m\big)$ with $R^\ast=\min_jR(g_j)$. If some candidate is perfect ($R^\ast=0$), the selected one has error $O(\log(K/\delta)/m)$. This refines the Hoeffding-based finite-grid oracle inequality of the cross-validation analysis (Section 4.4), whose excess term is $O(\sqrt{\log(K/\delta)/m})$ regardless of $R^\ast$.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space. No measurability of the selector or of the joint event is required; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (multiplicative Chernoff bounds) combined with the validation-selection rule of Section 4.4 (cross-validation); applied to the validation error of Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate oracle inequality for selecting among `K` candidates by minimum hold-out
(validation) error, via multiplicative Chernoff bounds (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5 and Appendix D): with probability at
least `1 − δ`, for every `j`, `R(g_sel) ≤ R(g_j) + 2√(2 R(g_j) log(2K/δ)/m) + 5 log(2K/δ)/m`. -/
theorem holdout_selection_fast_rate_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤ GeneralizationError D c (g j) +
          2 * Real.sqrt (2 * GeneralizationError D c (g j) * Real.log (2 * K / δ) / m) +
          5 * Real.log (2 * K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
