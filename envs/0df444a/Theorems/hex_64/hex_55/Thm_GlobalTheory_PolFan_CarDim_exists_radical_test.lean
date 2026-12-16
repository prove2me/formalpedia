-- Prove2me | Theorems.hex_64.hex_55.Thm_GlobalTheory_PolFan_CarDim_exists_radical_test
-- name    : GlobalTheory.PolFan.CarDim.exists_radical_test
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:17.385172+00:00
-- url     : https://prove2.me/theorems/64556673-9314-5d65-a2a3-c46a89652482
-- title:
--   Car Dim: exists radical test
-- statement:
--   The Car Dim construction uses the exists radical test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L86-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L86-L106

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim

theorem GlobalTheory.PolFan.CarDim.exists_radical_test {O : Type} [CommRing O] [IsNoetherianRing O] (bar : O → O) {X : Type} [AddCommGroup X]
    [Module O X] [Module.Finite O X] (K : Submodule O X) :
    ∃ hK : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) →
      0 ≤ hK β ∧ (hK β = 0 ↔ ∀ k ∈ K, ∀ y, β k y = 0) := by sorry
