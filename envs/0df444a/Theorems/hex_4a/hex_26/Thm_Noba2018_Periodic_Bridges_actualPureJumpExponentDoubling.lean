-- Prove2me | Theorems.hex_4a.hex_26.Thm_Noba2018_Periodic_Bridges_actualPureJumpExponentDoubling
-- name    : Noba2018.Periodic.Bridges.actualPureJumpExponentDoubling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:24:29.404893+00:00
-- url     : https://prove2.me/theorems/4a26aaa0-a18d-53eb-beda-4ce57a77e3c3
-- title:
--   Actual Gaussian-free exponent stays within a doubling bound
-- statement:
--   Split the compensated small jumps from the uniformly bounded large-jump integral and use the accepted superlinear exponent theorem.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_30.hex_de.Thm_AvramDividend_Classical_levy_large_negative_jump_unit_integrable
import Theorems.hex_3f.hex_c0.Thm_AvramDividend_Classical_psi_normalised_unbounded_small_jumps
import Theorems.hex_65.hex_2a.Thm_Noba2018_Periodic_Bridges_compensatedExpDoubling
import Theorems.hex_1c.hex_aa.Thm_Noba2018_Periodic_Bridges_exponentDoublingOfComponents
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.actualPureJumpExponentDoubling {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0)
    (hInf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν) = ⊤)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ θ : ℝ in atTop, L.ψ (2*θ)-q ≤ 8*(L.ψ θ-q) := by sorry
