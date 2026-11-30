-- Prove2me | Theorems.hex_a3.hex_b6.Thm_FoundationsML_ModelSelection_srm_deviation_tail_bound_pi_sq_div_six
-- name    : FoundationsML.ModelSelection.srm_deviation_tail_bound_pi_sq_div_six
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:26:21.014365+00:00
-- url     : https://prove2.me/theorems/a3b694e5-a144-5f6c-a516-53a552e0ad1c
-- title:
--   SRM inequality (4.5) with constant $\pi^2/6$: $\mathbb P[\sup_{h\in H}R(h)-F_{k(h)}(h)>\epsilon]\le\frac{\pi^2}{6}e^{-2m\epsilon^2}$
-- statement:
--   Inequality (4.5) of the SRM learning guarantee with the sharp constant $\pi^2/6$.
--
--   Let $D$ be a distribution on $\mathcal X$ and $c:\mathcal X\to\{-1,+1\}$ a measurable target. Let $(H_k)_{k\ge1}$ be nested sets of measurable $\{-1,+1\}$-valued hypotheses, $H_k\subseteq H_{k+1}$, with $H=\bigcup_{k\ge1}H_k$. Assume each $H_k$ is pointwise separable and its empirical Rademacher complexity is a measurable function of the sample. For a sample $S$ of size $m\ge1$ let
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}},$$
--   and let $k(h)$ be the least index with $h\in H_k$. Then for every $\epsilon>0$,
--   $$\mathbb P_{S\sim D^m}\Big[\sup_{h\in H}\big(R(h)-F_{k(h)}(h)\big)>\epsilon\Big]\ \le\ \frac{\pi^2}{6}\,e^{-2m\epsilon^2}.$$
--
--   The book's proof (p. 66) bounds this probability by $\sum_{k\ge1}e^{-2m\epsilon^2}/k^2=\frac{\pi^2}{6}e^{-2m\epsilon^2}$ and then by $2e^{-2m\epsilon^2}$, the form stated as (4.5) (`srm_deviation_tail_bound_eq_4_5`). This theorem keeps the sharper constant $\pi^2/6\approx1.645$. Correspondingly, the confidence term $\sqrt{\log(2/\delta)/(2m)}$ in Theorem 4.2 may be replaced by $\sqrt{\log(\pi^2/(6\delta))/(2m)}$.
--
--   **Formalization Note** "$\sup_{h\in H}(\cdot)>\epsilon$" is expressed as the existence of $h\in H$ exceeding $\epsilon$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, proof of Theorem 4.2, inequality (4.5) and the preceding union-bound display (p. 66)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Inequality (4.5) in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 66) with the exact union-bound constant:
`P[sup_{h∈H} R(h) − F_{k(h)}(h) > ε] ≤ (π²/6) e^{−2mε²}` (the book relaxes `π²/6` to `2`). -/
theorem srm_deviation_tail_bound_pi_sq_div_six {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (ε : ℝ) (hε : 0 < ε) :
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∃ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) ∧
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m))} ≤
      ENNReal.ofReal (Real.pi ^ 2 / 6 * Real.exp (-2 * m * ε ^ 2)) := by sorry

end FoundationsML.ModelSelection
