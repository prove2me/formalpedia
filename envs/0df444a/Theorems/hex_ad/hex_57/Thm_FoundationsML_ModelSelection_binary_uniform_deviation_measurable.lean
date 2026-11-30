-- Prove2me | Theorems.hex_ad.hex_57.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_measurable
-- name    : FoundationsML.ModelSelection.binary_uniform_deviation_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:24:03.90529+00:00
-- url     : https://prove2.me/theorems/ad574c38-efe7-5bbe-9e99-c29b058c7bf9
-- title:
--   Binary Rademacher generalization bound (Thm 3.5) under measurability of the deviation suprema
-- statement:
--   Generalization bound for binary classification via Rademacher complexity (Theorem 3.5 / Eq. (3.17)), under the measurability assumptions on the suprema that the book's proof uses.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c : X\to\{-1,+1\}$ a measurable target concept, and $H$ a nonempty set of measurable hypotheses $h : X\to\{-1,+1\}$. Write $R(h)=\Pr_{x\sim D}[h(x)\neq c(x)]$, $\widehat R_S(h)$ for the empirical error on a sample $S=(x_1,\dots,x_m)$, $\widehat{\mathfrak R}_S(H)$ for the empirical Rademacher complexity and $\mathfrak R_m(H)=\mathbb E_{S\sim D^m}\widehat{\mathfrak R}_S(H)$. Assume that the following three functions are measurable:
--
--   1. $S\mapsto\widehat{\mathfrak R}_S(H)$ (the book's footnote 3, p. 30);
--   2. the uniform deviation $S\mapsto\sup_{h\in H}\big(R(h)-\widehat R_S(h)\big)$ on $X^m$;
--   3. the ghost-sample deviation $(S,S')\mapsto\sup_{h\in H}\big(\widehat R_{S'}(h)-\widehat R_S(h)\big)$ on $X^m\times X^m$.
--
--   Then for every $m\ge1$ and $\delta\in(0,1)$, the event
--   $$\forall h\in H:\quad R(h)\le\widehat R_S(h)+\mathfrak R_m(H)+\sqrt{\frac{\log(1/\delta)}{2m}}$$
--   is measurable and has probability at least $1-\delta$ over $S\sim D^m$.
--
--   The three measurability assumptions are exactly what the book's proof (McDiarmid's inequality applied to the uniform deviation, followed by ghost-sample symmetrization) requires; assumption 1 alone does not suffice, as the disproof of the sibling statement `FoundationsML.RademacherVC.rademacher_generalization_bound_v2` shows. This lemma is the per-class ingredient of the SRM guarantee (Theorem 4.2).
--
--   **Formalization Note.** The conclusion is a conjunction of measurability of the good event and the probability bound written with `toReal`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 3.3 (proof pp. 31-33) and Theorem 3.5 / Eq. (3.17), p. 33; footnote 3, p. 30

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

theorem binary_uniform_deviation_measurable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h) (m : ℕ) (hm : 0 < m)
    (hsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H S))
    (hdev : Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H)))
    (hghost : Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
