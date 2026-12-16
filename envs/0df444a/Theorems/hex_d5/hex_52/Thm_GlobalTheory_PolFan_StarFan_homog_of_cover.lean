-- Prove2me | Theorems.hex_d5.hex_52.Thm_GlobalTheory_PolFan_StarFan_homog_of_cover
-- name    : GlobalTheory.PolFan.StarFan.homog_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:36.508492+00:00
-- url     : https://prove2.me/theorems/d5525442-d83f-5ae5-b509-cc6bb084f152
-- title:
--   Star Fan: homog of cover
-- statement:
--   The Star Fan construction uses the homog of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolyFanOfStarSubdivisionCells.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolyFanOfStarSubdivisionCells.lean#L9-L21

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_67.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuperadditiveOfCellsCoverConeStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAutStatement
import Definitions.hex_c5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyFanOfStarSubdivisionCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarFan

theorem GlobalTheory.PolFan.StarFan.homog_of_cover : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], (∀ B ∈ psdCone bar X, ∃ (e : X ≃ₗ[O] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell bar φ γ ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i)) → ∀ B ∈ psdCone bar X, ∀ t : ℝ, 0 ≤ t → evalR φ (t • B) = t * evalR φ B := by sorry
