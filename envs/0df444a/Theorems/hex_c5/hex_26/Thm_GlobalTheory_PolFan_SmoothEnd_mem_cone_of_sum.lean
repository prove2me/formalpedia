-- Prove2me | Theorems.hex_c5.hex_26.Thm_GlobalTheory_PolFan_SmoothEnd_mem_cone_of_sum
-- name    : GlobalTheory.PolFan.SmoothEnd.mem_cone_of_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:52:32.446231+00:00
-- url     : https://prove2.me/theorems/c526c248-2fb7-572c-b95f-08fc76541471
-- title:
--   Smooth End: mem cone of sum
-- statement:
--   The Smooth End construction uses the mem cone of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L196-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L196-L233

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumMulEqOfSumToRealEq
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.SmoothEnd

theorem GlobalTheory.PolFan.SmoothEnd.mem_cone_of_sum : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (γ' : Fin m' → LinearMap.BilinForm ℤ X), IsCell bar φ γ → IsCell bar φ γ' → ∀ (c : Fin m' → ℝ), (∀ i, 0 ≤ c i) → ∑ j, toReal (γ j) = ∑ i, c i • toReal (γ' i) → ∀ j, ∃ a : Fin m' → ℝ, (∀ i, 0 ≤ a i) ∧ toReal (γ j) = ∑ i, a i • toReal (γ' i) := by sorry
