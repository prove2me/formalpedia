-- Prove2me | Theorems.hex_ae.hex_dd.Thm_FoundationsML_ModelSelection_holdout_selection_one_plus_eps_oracle_inequality
-- name    : FoundationsML.ModelSelection.holdout_selection_one_plus_eps_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:57.258296+00:00
-- url     : https://prove2.me/theorems/aeddb110-10a6-590e-a040-6cec3e884c7d
-- title:
--   Factor-$(1+\varepsilon)^2$ oracle inequality for validation selection
-- statement:
--   An oracle inequality for validation-based selection whose multiplicative constant can be made arbitrarily close to $1$, with a fast $\log(K/\delta)/m$ deviation term.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be any index minimizing the validation error, as in the cross-validation rule (4.7). Write $R(g)$ for the generalization error. Then for every $0<\varepsilon\le1$ and $\delta>0$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$R(g_{\hat\jmath})\le(1+\varepsilon)^2\,R(g_j)+\frac{(1+\varepsilon)(3+\varepsilon)}{2\varepsilon}\cdot\frac{\log(2K/\delta)}{m}.$$
--
--   For $\varepsilon=1$ this gives the constant $4$. As $\varepsilon\to0$ the multiplicative constant approaches $1$, while the additive term grows like $\frac{3\log(2K/\delta)}{2\varepsilon m}$. Choosing $\varepsilon\asymp\sqrt{\log(K/\delta)/(m\min_jR(g_j))}$ recovers the familiar form
--   $$R(g_{\hat\jmath})\le\min_jR(g_j)+O\Big(\sqrt{\min_jR(g_j)\,\log(K/\delta)/m}+\log(K/\delta)/m\Big).$$
--   This interpolates between the $O(\sqrt{\log(K/\delta)/m})$ guarantee of the Hoeffding-based analysis in Section 4.4 and the fast rate in the low-error regime.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7)), pp. 68-71; exponential-moment (Chernoff) argument of Appendix D with a union bound over 2K one-sided events

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Near-optimal-constant oracle inequality for selecting among `K` fixed candidates by minimal
validation error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.4, eq. (4.7); exponential-moment argument of Appendix D): for `0 < ε ≤ 1`, with
probability at least `1 − δ`, `R(g_sel) ≤ (1 + ε)² R(g_j) + (1 + ε)(3 + ε) log(2K/δ) / (2 ε m)`
for every `j`. -/
theorem holdout_selection_one_plus_eps_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (g j) +
            (1 + ε) * (3 + ε) * Real.log (2 * K / δ) / (2 * ε * m)}).toReal := by sorry

end FoundationsML.ModelSelection
