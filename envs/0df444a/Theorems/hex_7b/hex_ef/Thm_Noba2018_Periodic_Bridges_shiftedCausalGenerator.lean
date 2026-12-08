-- Prove2me | Theorems.hex_7b.hex_ef.Thm_Noba2018_Periodic_Bridges_shiftedCausalGenerator
-- name    : Noba2018.Periodic.Bridges.shiftedCausalGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:27.698569+00:00
-- url     : https://prove2.me/theorems/7bef9db0-b0c8-5a92-b9fe-43033e5a0e50
-- title:
--   Generator of a Shifted Causal Profile
-- statement:
--   Translate the positive-side generator identity and use the exact vanishing jets to include the barrier and all reserves below it.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_73.hex_68.Thm_Noba2018_Periodic_Bridges_discountedGeneratorZeroPast
import Theorems.hex_3d.hex_38.Thm_Noba2018_Periodic_Bridges_discountedGeneratorTranslation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.shiftedCausalGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (U A : ℝ → ℝ)
    (hZero : ∀ t ≤ 0, U t = 0)
    (h1 : deriv U 0 = 0)
    (h2 : L.σ = 0 ∨ iteratedDeriv 2 U 0 = 0)
    (hPositive : ∀ t > 0, L.GeneratorIntegrable U t ∧ discountedGenerator L q U t = A t)
    (x : ℝ) :
    let F (z : ℝ) := U (z-b)
    L.GeneratorIntegrable F x ∧ discountedGenerator L q F x = if x ≤ b then 0 else A (x-b) := by sorry
