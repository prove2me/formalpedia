-- Prove2me | Theorems.hex_a3.hex_1f.Thm_GlobalTheory_PolFan_carrierDim_le_of_add_cell
-- name    : GlobalTheory.PolFan.carrierDim_le_of_add_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:33:01.696347+00:00
-- url     : https://prove2.me/theorems/a31ff710-59fc-5008-adfe-23ad795920b2
-- title:
--   Pol Fan: carrier Dim le of add cell
-- statement:
--   The Pol Fan construction uses the carrier Dim le of add cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimLeOfAddCellGenerators.lean#L10-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimLeOfAddCellGenerators.lean#L10-L66

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.carrierDim_le_of_add_cell : ∀ (O : Type) [CommRing O] (bar : O → O) (q : ℕ) (ψ lab : InvFun O), IsCarrierDim bar q ψ lab → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (b : ℕ) (v : Fin b → LinearMap.BilinForm ℤ X), IsCell bar ψ v → ∀ β₀ ∈ balForms bar X, (∀ y, 0 ≤ β₀ y y) → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone v β₀ → ∀ (c₀ : ℝ) (c : Fin b → ℝ), 0 < c₀ → (∀ k, 0 ≤ c k) → toReal β = c₀ • toReal β₀ + ∑ k, c k • toReal (v k) → lab.evalZ β₀ ≤ lab.evalZ β := by sorry
