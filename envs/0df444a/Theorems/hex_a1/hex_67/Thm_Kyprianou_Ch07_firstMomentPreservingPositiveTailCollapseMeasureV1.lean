-- Prove2me | Theorems.hex_a1.hex_67.Thm_Kyprianou_Ch07_firstMomentPreservingPositiveTailCollapseMeasureV1
-- name    : Kyprianou.Ch07.firstMomentPreservingPositiveTailCollapseMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T18:08:07.484486+00:00
-- url     : https://prove2.me/theorems/a1678d41-66d0-5328-ae3e-a810abb72f84
-- title:
--   First-moment preserving collapse of the positive jump tail
-- statement:
--   Split a centred unit-band jump measure into a common core and finite positive tail. Replace the positive tail by an atom at the cutoff with the same first moment. The collapsed measure remains a Lévy measure of unbounded variation, and has the stated exact positive and negative restrictions.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.firstMomentPreservingPositiveTailCollapseMeasureV1 (Pi : Measure ℝ) (Kp Kn : NNReal) (e : ℝ)
    (he : 0 < e) (he1 : e ≤ 1) (hPi : IsLevyMeasure Pi)
    (hPositive : (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) :
    let core := Pi.restrict (Icc (-1) e) + (Kn:ENNReal) • Measure.dirac (-1)
    let tail := Pi.restrict (Ioc e 1) + (Kp:ENNReal) • Measure.dirac 1
    let m := (∫⁻ z in Ioc e 1, ENNReal.ofReal z ∂Pi) + (Kp:ENNReal)
    let atom := (m / ENNReal.ofReal e) • Measure.dirac e
    let nu := core + atom
    (Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1) = core + tail) ∧
    IsLevyMeasure core ∧ IsLevyMeasure nu ∧
    core (Icc (-1) 1)ᶜ = 0 ∧ nu (Icc (-1) 1)ᶜ = 0 ∧
    tail univ < ⊤ ∧ atom univ < ⊤ ∧ m < ⊤ ∧
    Integrable (fun z : ℝ => z) tail ∧ Integrable (fun z : ℝ => z) atom ∧
    (∫ z,z ∂tail) = (∫ z,z ∂atom) ∧
    nu.restrict (Ioc 0 1) = Pi.restrict (Ioc 0 e) + atom ∧
    nu.restrict (Ico (-1) 0) = Pi.restrict (Ico (-1) 0) + (Kn:ENNReal) • Measure.dirac (-1) ∧
    ¬ ((∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂nu) < ⊤) := by sorry
