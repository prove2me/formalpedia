-- Prove2me | Theorems.hex_5a.hex_1f.Thm_RamanujanLostNotebook_PartI_lemma_14_4_3
-- name    : RamanujanLostNotebook.PartI.lemma_14_4_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:48:01.081748+00:00
-- url     : https://prove2.me/theorems/5a1fe763-a3b8-404e-b8a0-31cbde014976
-- title:
--   Transformation between the two endpoint integrals
-- statement:
--   For α,β>0, αβ=π², q=e^(−2α), Q=e^(−2β), ∫_Q^1 f(−t)⁵/f(−t⁵) dt/t=√5∫₀^q f(−t)⁵/f(−t^(1/5)) dt/t^(4/5). Both improper endpoint integrals are absolutely convergent. The full denominators f(−t⁵)t and f(−t^(1/5))t^(4/5) are nonzero on Q<t<1 and 0<t<q, respectively.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.4.3, p. 324, eq. (14.4.6).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem lemma_14_4_3 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hprod : α * β = Real.pi ^ 2) :
    let q := Real.exp (-2 * α)
    let Q := Real.exp (-2 * β)
    (∀ t : ℝ, t ∈ Set.Ioo Q 1 →
      (eulerF ((t : ℂ) ^ 5)).re * t ≠ 0) ∧
    (∀ t : ℝ, t ∈ Set.Ioo 0 q →
      (eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
        Real.rpow t (4 / 5 : ℝ) ≠ 0) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF ((t : ℂ) ^ 5)).re * t))
      (Set.Ioo Q 1) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
            Real.rpow t (4 / 5 : ℝ)))
      (Set.Ioo 0 q) ∧
    (∫ t in Set.Ioo Q 1,
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF ((t : ℂ) ^ 5)).re * t)) =
      Real.sqrt 5 *
        ∫ t in Set.Ioo 0 q,
          (eulerF (t : ℂ)).re ^ 5 /
            ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
              Real.rpow t (4 / 5 : ℝ)) := by sorry
end RamanujanLostNotebook.PartI
