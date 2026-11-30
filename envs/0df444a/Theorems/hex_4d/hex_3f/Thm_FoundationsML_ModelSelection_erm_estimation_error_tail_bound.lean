-- Prove2me | Theorems.hex_4d.hex_3f.Thm_FoundationsML_ModelSelection_erm_estimation_error_tail_bound
-- name    : FoundationsML.ModelSelection.erm_estimation_error_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:10.147183+00:00
-- url     : https://prove2.me/theorems/4d3f2ceb-0ec6-4cc7-9f05-bed7f83ac939
-- title:
--   ERM estimation error tail: $\mathbb P[R(h^{\rm ERM}_S)-\inf_HR>\epsilon]\le2e^{-2m[\epsilon/2-\mathfrak R_m(H)]^2}$
-- statement:
--   Exponential tail bound for the estimation error of ERM (Section 4.2).
--
--   Let $D$ be a distribution on $\mathcal X$ and $c:\mathcal X\to\{-1,+1\}$ a measurable target. Let $H$ be a nonempty, pointwise separable set of measurable hypotheses $h:\mathcal X\to\{-1,+1\}$, with generalization error $R(h)$, empirical error $\widehat R_S(h)$ and Rademacher complexity $\mathfrak R_m(H)$, where $m\ge1$. Let $S\mapsto h^{\rm ERM}_S\in H$ be any empirical risk minimizer, i.e. $\widehat R_S(h^{\rm ERM}_S)\le\widehat R_S(h)$ for all $h\in H$. Then for every $\epsilon>2\,\mathfrak R_m(H)$,
--   $$\mathbb P_{S\sim D^m}\Big[R(h^{\rm ERM}_S)-\inf_{h\in H}R(h)>\epsilon\Big]\ \le\ 2\exp\Big(-2m\Big[\frac\epsilon2-\mathfrak R_m(H)\Big]^2\Big).$$
--
--   After Proposition 4.1 the book states that the right-hand side of (4.3), $\mathbb P[\sup_{h\in H}|R(h)-\widehat R_S(h)|>\frac\epsilon2]$, "can be bounded by $2e^{-2m[\epsilon-\mathfrak R_m(H)]^2}$". Because (4.3) involves the threshold $\epsilon/2$, the bound obtained from the Chapter 3 generalization bound is $2e^{-2m[\epsilon/2-\mathfrak R_m(H)]^2}$. This theorem proves that corrected form for the estimation error of ERM. It shows that the estimation error is small with high probability once $\mathfrak R_m(H)$ is small and $m$ is large.
--
--   **Formalization Note** The probability is the outer measure of the event, so no measurability of $S\mapsto h^{\rm ERM}_S$ is required. Pointwise separability of $H$, via a countable dense $H_0$, is assumed so that the uniform deviation event is measurable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.2, Proposition 4.1 (4.3) and the remark following it (p. 63); Theorem 3.5 (p. 33)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Tail bound for the estimation error of ERM (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.2, p. 63, remark after Proposition 4.1, with the
factor `ε/2` coming from (4.3)): for a `{−1,+1}`-valued, pointwise separable `H` and any empirical
risk minimizer `h_S^{ERM}`, if `ε > 2 R_m(H)` then
`P_S[R(h_S^{ERM}) − inf_{h∈H} R(h) > ε] ≤ 2 exp(−2m (ε/2 − R_m(H))^2)`
(outer measure; no measurability of `S ↦ h_S^{ERM}` is assumed). -/
theorem erm_estimation_error_tail_bound {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (erm : (Fin m → X) → (X → ℝ)) (herm_mem : ∀ S, erm S ∈ H)
    (herm_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (erm S) ≤ EmpiricalError S c h)
    (ε : ℝ) (hε : 2 * RademacherComplexity D H m < ε) :
    (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        ε < GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H)}).toReal ≤
      2 * Real.exp (-2 * m * (ε / 2 - RademacherComplexity D H m) ^ 2) := by sorry

end FoundationsML.ModelSelection
