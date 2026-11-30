-- Prove2me | Theorems.hex_64.hex_62.Thm_FoundationsML_ModelSelection_cv_vs_srm_selected_index
-- name    : FoundationsML.ModelSelection.cv_vs_srm_selected_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:28:00.421571+00:00
-- url     : https://prove2.me/theorems/6462e265-c02e-490e-8696-683ec9ac633e
-- title:
--   Cross-validation versus SRM (Theorem 4.4) with the selected CV index
-- statement:
--   Cross-validation versus SRM (Theorem 4.4), with the cross-validation index made explicit.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c:X\to\{-1,+1\}$ a measurable target, and $(H_k)_{k\ge1}$ a nested family of sets of measurable $\{-1,+1\}$-valued hypotheses. A sample of size $m\ge1$ is split into a training sample $S_1$ of size $m_1=(1-\alpha)m$ and a validation sample $S_2$ of size $m_2=\alpha m$, $0<\alpha<1$, drawn independently from $D^{m_1}$ and $D^{m_2}$. For every $k\ge1$ let $h_{S_1,k}\in H_k$ be an ERM solution on $S_1$ within $H_k$. Cross-validation selects an index $k^{CV}=k^{CV}(S_1,S_2)\ge1$ and returns $h_S^{CV}=h_{S_1,k^{CV}}$, a candidate with least empirical error on $S_2$ (Eq. 4.7). Let $h_{S_1}^{SRM}$ be the SRM hypothesis trained on $S_1$; it is the ERM candidate of its own index, $h_{S_1}^{SRM}=h_{S_1,k(h_{S_1}^{SRM})}$, where $k(h)$ is the least index with $h\in H_k$. Then for any $\delta\in(0,1)$, with probability at least $1-\delta$ over $(S_1,S_2)$,
--   $$R(h_S^{CV})-R(h_{S_1}^{SRM})\le 2\sqrt{\frac{\log\max\big(k^{CV},\,k(h_{S_1}^{SRM})\big)}{\alpha m}}+2\sqrt{\frac{\log\frac4\delta}{2\alpha m}}.$$
--
--   This is the bound that the book's proof establishes. The book states it with $k(h_S^{CV})$, the least index of a set containing $h_S^{CV}$, in place of the selected index $k^{CV}$. Since $k(h_S^{CV})\le k^{CV}$, that version is stronger, and it fails when ERM solutions are not unique: the candidates $h_{S_1,k}$ for large $k$ may be distinct empirical-risk minimizers lying already in $H_1$ (for example memorizers of $S_1$), cross-validation can select one that also fits $S_2$ while having large risk, and then the penalty $\sqrt{\log k(h_S^{CV})/(\alpha m)}=0$ no longer pays for the selection among infinitely many candidates.
--
--   **Formalization Note.** Compared with the disproved `cv_vs_srm_v2`, the selector `hCV_eq` is replaced by the explicit index `kCV` with `hCV S1 S2 = hERMk S1 (kCV S1 S2)`, the link `hSRM1_eq` ties the SRM hypothesis to the ERM candidate of its index (the book's SRM output is an ERM of $H_{k(h^{SRM})}$), and `hCV_mem`, `hHk_sup` are dropped as unnecessary. No measurability of the selectors in $S_1$ is assumed; the probability of the (possibly non-measurable) event is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Theorem 4.4 and its proof, pp. 69-70; Eq. (4.7)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.4 (Cross-validation versus SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., MIT Press 2018, p. 69), corrected: `kCV S1 S2` is the index selected by
cross-validation (`h_S^CV = h_{S1,kCV}^ERM`), the SRM hypothesis on `S1` is the ERM candidate of
its own index `k(h_{S1}^SRM)`, and the bound uses `max(kCV, k(h_{S1}^SRM))`. -/
theorem cv_vs_srm_selected_index {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m m1 m2 : ℕ) (hm : 0 < m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hCV : (Fin m1 → X) → (Fin m2 → X) → (X → ℝ))
    (hSRM1 : (Fin m1 → X) → (X → ℝ))
    (hERMk : (Fin m1 → X) → ℕ → (X → ℝ))
    (hERMk_mem : ∀ S1 k, 1 ≤ k → hERMk S1 k ∈ Hk k)
    (hERMk_min : ∀ S1 k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hERMk S1 k) ≤ EmpiricalError S1 c h)
    (kCV : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkCV : ∀ S1 S2, 1 ≤ kCV S1 S2 ∧ hCV S1 S2 = hERMk S1 (kCV S1 S2))
    (hCV_min : ∀ S1 S2, ∀ k, 1 ≤ k →
      EmpiricalError S2 c (hCV S1 S2) ≤ EmpiricalError S2 c (hERMk S1 k))
    (hSRM1_mem : ∀ S1, ∃ k, 1 ≤ k ∧ hSRM1 S1 ∈ Hk k)
    (hSRM1_eq : ∀ S1, hSRM1 S1 = hERMk S1 (LeastIndex Hk (hSRM1 S1)))
    (hSRM1_min : ∀ S1, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hSRM1 S1) +
          RademacherComplexity D (Hk (LeastIndex Hk (hSRM1 S1))) m1 +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM1 S1)) / m1) ≤
        EmpiricalError S1 c h + RademacherComplexity D (Hk k) m1 + Real.sqrt (Real.log k / m1))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
      {p : (Fin m1 → X) × (Fin m2 → X) |
        GeneralizationError D c (hCV p.1 p.2) - GeneralizationError D c (hSRM1 p.1) ≤
          2 * Real.sqrt (Real.log
              (max (kCV p.1 p.2) (LeastIndex Hk (hSRM1 p.1))) / (α * m)) +
          2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m))}).toReal := by sorry

end FoundationsML.ModelSelection
