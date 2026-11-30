-- Prove2me | Theorems.hex_55.hex_56.Thm_FD1D_FiniteLaw_integral_le_of_map_eq_of_expect_le
-- name    : FD1D.FiniteLaw.integral_le_of_map_eq_of_expect_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:45:54.191434+00:00
-- url     : https://prove2.me/theorems/5556aad1-0fdc-5bc9-85f4-5364d7a2476d
-- title:
--   Finite Law: integral le of map eq of expect le
-- statement:
--   A convenient final-bound form of `integral_le_expect_of_map_eq`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L112-L124
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L112-L124

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]

theorem FD1D.FiniteLaw.integral_le_of_map_eq_of_expect_le
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace Ω]
    (P : Measure Ω) (μ : FiniteLaw α)
    (X : Ω → α) (cost : Ω → ℝ) (bound : α → ℝ) (B : ℝ)
    (hX : AEMeasurable X P)
    (hcost : Integrable cost P)
    (hpoint : ∀ᵐ ω ∂P, cost ω ≤ bound (X ω))
    (hmap : Measure.map X P = μ.toMeasure)
    (hbound : μ.expect bound ≤ B) :
    ∫ ω, cost ω ∂P ≤ B := by sorry
