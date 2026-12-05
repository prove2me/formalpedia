-- Prove2me | Theorems.hex_8b.hex_3a.Thm_Kyprianou_Ch08_StageB_actual_stopped_height_identifies_zero_calendar_exponent
-- name    : Kyprianou.Ch08.StageB.actual_stopped_height_identifies_zero_calendar_exponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:16:07.725408+00:00
-- url     : https://prove2.me/theorems/8b3a13f1-3cb5-57a2-bd01-6f8e551f10af
-- title:
--   The genuine stopped height law identifies the actual height exponent
-- statement:
--   The zero-calendar exponent of an actual inverse local-time clock agrees with the scalar killed Laplace exponent of any genuine killed height model with the same joint stopped-height and lifetime law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_89.hex_31.Thm_Kyprianou_Ch05_killedPotential_aliveLaplace_lintegral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal

/-- Equality of stopped-height laws identifies a genuine killed model's
scalar exponent with the actual inverse clock's zero-calendar exponent. -/

theorem Kyprianou.Ch08.StageB.actual_stopped_height_identifies_zero_calendar_exponent {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ≥0)
    (G : ℝ≥0 → Γ → ℝ≥0) (E : Γ → WithTop ℝ≥0)
    (η d : ℝ) (Pi : Measure ℝ) (K κ : ℝ → ℝ)
    (hY : IsKilledSubordinator Q (fun t z => (G t z : ℝ)) E η)
    (hK : IsKilledLaplaceTriplet η d Pi K)
    (hLap : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ z, Real.exp (-β * (G t z : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (K β - η)))
    (hClock : ∀ β : ℝ, 0 ≤ β →
      (∫ z, let t := inverseLocalTime L 1 z
        if t = ⊤ then (0 : ℝ) else Real.exp (-β * runningMaximum X (t.untopD 0) z) ∂P)
        = Real.exp (-κ β))
    (hMax : ∀ᵐ z ∂P, ∀ t, 0 ≤ runningMaximum X t z) :
    let D (z : Ω) := sSup ((fun t : ℝ≥0 => (L t z : WithTop ℝ≥0)) '' univ)
    let A (z : Ω) := (D z, fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < D z then
      ((runningMaximum X ((inverseLocalTime L t z).untopD 0) z).toNNReal : WithTop ℝ≥0)
      else ⊤)
    let B (z : Γ) := (E z, fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < E z then
      (G t z : WithTop ℝ≥0) else ⊤)
    Measurable A → Measurable B → P.map A = Q.map B →
    ∀ β : ℝ, 0 ≤ β → κ β = K β := by sorry
