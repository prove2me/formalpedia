-- Prove2me | Theorems.hex_4c.hex_0f.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_measurable
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:24:38.099578+00:00
-- url     : https://prove2.me/theorems/4c0f5029-ef11-473d-8a0e-65c58a8cb8a2
-- title:
--   SRM learning guarantee (Theorem 4.2) with explicit measurability of deviation suprema
-- statement:
--   Structural risk minimization learning guarantee (Theorem 4.2), with the measurability assumptions of the book's proof stated explicitly.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c : X\to\{-1,+1\}$ a measurable target concept, and $(H_k)_{k\ge1}$ a nested family of sets of measurable hypotheses $h : X\to\{-1,+1\}$ with $H=\bigcup_{k\ge1}H_k\ne\emptyset$. For $h\in H$ let $k(h)$ be the least index with $h\in H_{k(h)}$. Let $m\ge1$ and assume, for every $k\ge1$, that the following functions are measurable: $S\mapsto\widehat{\mathfrak R}_S(H_k)$, $S\mapsto\sup_{h\in H_k}\big(R(h)-\widehat R_S(h)\big)$ and $(S,S')\mapsto\sup_{h\in H_k}\big(\widehat R_{S'}(h)-\widehat R_S(h)\big)$. Let $h_S^{SRM}$ be any selection rule that, for every sample $S$ of size $m$, returns a hypothesis of $H$ minimizing
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}$$
--   over all $k\ge1$ and $h\in H_k$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   This is the book's Theorem 4.2. The book's proof applies the Rademacher bound (Theorem 3.5) to each $H_k$, and that bound is derived through McDiarmid's inequality for the uniform deviation and a ghost-sample symmetrization; the two extra measurability hypotheses are precisely what those steps need, and they are not implied by the measurability of $\widehat{\mathfrak R}_S(H_k)$ alone (assumed in `srm_learning_guarantee_v2`).
--
--   **Formalization Note.** All hypotheses and the conclusion are copied verbatim from `srm_learning_guarantee_v2`; the additions are `hHk_dev` and `hHk_ghost`. The probability of a possibly non-measurable event is Lean's outer measure, as in the original statement.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2, p. 66 (proof pp. 66-67, Eq. (4.5)); footnote 3, p. 30

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM learning guarantee; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., MIT Press 2018, p. 66) with the measurability that the book's proof
uses made explicit: besides `hHk_sup`, the uniform deviation `S ↦ sup_{h∈H_k}(R(h) − R̂_S(h))`
(`hHk_dev`) and the ghost-sample deviation `(S,S') ↦ sup_{h∈H_k}(R̂_{S'}(h) − R̂_S(h))`
(`hHk_ghost`) are measurable for every `k ≥ 1`. Otherwise identical to
`srm_learning_guarantee_v2`. -/
theorem srm_learning_guarantee_measurable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
