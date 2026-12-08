-- Prove2me | Theorems.hex_a1.hex_0d.Thm_Noba2018_Periodic_Bridges_discountedGeneratorOfEqOnLeft
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorOfEqOnLeft
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:28:04.988726+00:00
-- url     : https://prove2.me/theorems/a10d9e09-7a46-50d1-91aa-42186ec5f4c9
-- title:
--   Negative-Jump Generator Locality from the Left
-- statement:
--   For twice differentiable tests, equality at all lower reserves fixes the lower-side derivatives and every negative jump in the generator.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorOfEqOnLeft {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (f g : ℝ → ℝ)
    (h : EqOn f g (Iic x)) (hF : ContDiffAt ℝ 2 f x) (hG : ContDiffAt ℝ 2 g x) :
    (L.GeneratorIntegrable f x ↔ L.GeneratorIntegrable g x) ∧
      discountedGenerator L q f x = discountedGenerator L q g x := by sorry
