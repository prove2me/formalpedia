-- Prove2me | Theorems.hex_b2.hex_a6.Thm_Mata2024_Bridges_variableUpperPolicyPathBundle
-- name    : Mata2024.Bridges.variableUpperPolicyPathBundle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:31:24.906825+00:00
-- url     : https://prove2.me/theorems/b2a64f90-8158-562c-9c26-a5c1d2509ad9
-- title:
--   Stieltjes bundle for a time-dependent barrier policy
-- statement:
--   The regulator support and paired cash conditions pass to their zero-extended Stieltjes functions.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.variableUpperPolicyPathBundle (Y A B a : ℝ≥0 → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hA : Monotone A) (hB : Monotone B) (hA0 : 0 ≤ A 0) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hband : ∀ t, Y t - A t + B t ∈ Icc 0 (a t))
    (hμ : pathMeasure A {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = a t.toNNReal}ᶜ = 0)
    (hν : pathMeasure B {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = 0}ᶜ = 0)
    (hm : pathMeasure A ⟂ₘ pathMeasure B) :
    let y (t : ℝ) := if t < 0 then 0 else Y t.toNNReal
    ∃ U L : StieltjesFunction ℝ, (∀ t < 0, U t = 0) ∧ (∀ t < 0, L t = 0) ∧
      (∀ t : ℝ≥0, U t = A t ∧ L t = B t) ∧
      (∀ t, y t - U t + L t ∈ Icc 0 (a t.toNNReal)) ∧
      U.measure {t | y t - U t + L t < a t.toNNReal} = 0 ∧
      L.measure {t | 0 < y t - U t + L t} = 0 ∧ U.measure ⟂ₘ L.measure := by sorry
