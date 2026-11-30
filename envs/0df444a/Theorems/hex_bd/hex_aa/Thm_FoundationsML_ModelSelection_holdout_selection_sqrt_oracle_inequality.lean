-- Prove2me | Theorems.hex_bd.hex_aa.Thm_FoundationsML_ModelSelection_holdout_selection_sqrt_oracle_inequality
-- name    : FoundationsML.ModelSelection.holdout_selection_sqrt_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:09:20.693332+00:00
-- url     : https://prove2.me/theorems/bdaadb0d-7e2c-5798-87d7-eddbae0360d7
-- title:
--   Square-root oracle inequality for validation selection: $R(g_{\hat\jmath})\le R(g_j)+4\sqrt{3R(g_j)L/m}+8L/m$
-- statement:
--   A variance-sensitive oracle inequality for validation-based selection: the deviation from a comparator scales like $\sqrt{R\cdot\log(K/\delta)/m}$, where $R$ is the comparator's error, plus a fast $\log(K/\delta)/m$ term.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be any index minimizing the validation error, as in the cross-validation rule (4.7). Write $R(g)$ for the generalization error and $L=\log(2K/\delta)$. Then for every candidate $j$ and every $\delta>0$, with probability at least $1-\delta$,
--   $$R(g_{\hat\jmath})\le R(g_j)+4\sqrt{\frac{3\,R(g_j)\,L}{m}}+\frac{8L}{m}.$$
--
--   Applied to the best candidate, $R(g_{\hat\jmath})\le R^\ast+O\big(\sqrt{R^\ast\log(K/\delta)/m}+\log(K/\delta)/m\big)$ with $R^\ast=\min_jR(g_j)$. This interpolates between the $O(\sqrt{\log(K/\delta)/m})$ rate of the Hoeffding-based analysis of Section 4.4, attained when $R^\ast$ is of constant order, and the fast rate $O(\log(K/\delta)/m)$ when $R^\ast=0$.
--
--   **Formalization Note.** For $\delta\ge1$ the statement is trivial. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7)), pp. 68-71; multiplicative exponential-moment bounds of Appendix D with an optimized multiplicative constant

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Bernstein-type ("square-root") oracle inequality for selecting among `K` fixed candidates by minimal
validation error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.4, eq. (4.7)): for every candidate `j`, with probability at least `1 − δ`,
`R(g_sel) ≤ R(g_j) + 4 √(3 R(g_j) L / m) + 8 L / m`, where `L = log(2K/δ)`. -/
theorem holdout_selection_sqrt_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (j : Fin K) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c (g (sel S)) ≤ GeneralizationError D c (g j) +
          4 * Real.sqrt (3 * GeneralizationError D c (g j) * Real.log (2 * K / δ) / m) +
          8 * Real.log (2 * K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
