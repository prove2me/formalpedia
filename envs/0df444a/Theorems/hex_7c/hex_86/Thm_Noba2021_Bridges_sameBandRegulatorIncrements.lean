-- Prove2me | Theorems.hex_7c.hex_86.Thm_Noba2021_Bridges_sameBandRegulatorIncrements
-- name    : Noba2021.Bridges.sameBandRegulatorIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:27:55.100005+00:00
-- url     : https://prove2.me/theorems/7c86a533-1aa2-5966-8037-926d7990ff86
-- title:
--   Ordered reserves have opposite cash increment comparisons
-- statement:
--   Before coalescence only the closer regulator can act, meeting atoms preserve the comparison, and subsequent increments coincide.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_eb.hex_e3.Thm_Noba2021_Bridges_firstCoalescenceOn
import Theorems.hex_fc.hex_1e.Thm_Noba2021_Bridges_stieltjesNullContact
import Theorems.hex_f0.hex_83.Thm_Noba2021_Bridges_equalReserveRestart
import Mathlib
open MeasureTheory Set Filter Function
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.sameBandRegulatorIncrements (Y Z : ℝ → ℝ) (a e : ℝ) (ha : 0 < a)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (hZ : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (ho : ∀ u ≥ 0, Y u-L₁ u+R₁ u ≤ Z u-L₂ u+R₂ u)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    L₁ t-L₁ s ≤ L₂ t-L₂ s ∧ R₂ t-R₂ s ≤ R₁ t-R₁ s := by sorry
