-- Prove2me | Theorems.hex_76.hex_08.Thm_GlobalTheory_PolFan_SmoothEnd_ray_of_mem_cone
-- name    : GlobalTheory.PolFan.SmoothEnd.ray_of_mem_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:51:59.745559+00:00
-- url     : https://prove2.me/theorems/7608732a-1bc6-5bb3-9c1e-a299a4eda3a0
-- title:
--   Smooth End: ray of mem cone
-- statement:
--   The Smooth End construction uses the ray of mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L286-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L286-L383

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

theorem GlobalTheory.PolFan.SmoothEnd.ray_of_mem_cone : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (γ' : Fin m' → LinearMap.BilinForm ℤ X), IsCone bar φ γ → IsCell bar φ γ' → ∀ (a : Fin m → Fin m' → ℝ), (∀ j i, 0 ≤ a j i) → (∀ j, toReal (γ j) = ∑ i, a j i • toReal (γ' i)) → ∀ j, ∃ (i : Fin m') (k n : ℕ), 0 < k ∧ 0 < n ∧ (k : ℤ) • γ' i = (n : ℤ) • γ j := by sorry
