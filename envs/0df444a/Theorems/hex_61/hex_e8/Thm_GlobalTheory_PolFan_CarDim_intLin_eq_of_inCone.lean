-- Prove2me | Theorems.hex_61.hex_e8.Thm_GlobalTheory_PolFan_CarDim_intLin_eq_of_inCone
-- name    : GlobalTheory.PolFan.CarDim.intLin_eq_of_inCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:48.149322+00:00
-- url     : https://prove2.me/theorems/61e89a01-a674-53a8-a08a-aea50aa92e0b
-- title:
--   Car Dim: int Lin eq of in Cone
-- statement:
--   The Car Dim construction uses the int Lin eq of in Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L112-L125

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.PolFan.CarDim.intLin_eq_of_inCone {O : Type} [CommRing O] (φ : InvFun O) {Y : Type} [AddCommGroup Y] [Module O Y]
    [Module.Finite O Y] {n : ℕ} {γ : Fin n → LinearMap.BilinForm ℤ Y} (hl : φ.LinearOn γ) {N : ℕ}
    {ℓ : LinearMap.BilinForm ℤ Y →ₗ[ℤ] ℤ} (h1 : ∀ i, (ℓ (γ i) : ℝ) = N * φ.evalZ (γ i)) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) {b : LinearMap.BilinForm ℤ Y} (hb : toReal b = ∑ i, c i • toReal (γ i)) :
    (ℓ b : ℝ) = N * φ.evalZ b := by sorry
