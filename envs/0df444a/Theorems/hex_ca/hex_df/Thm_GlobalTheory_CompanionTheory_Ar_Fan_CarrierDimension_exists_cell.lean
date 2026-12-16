-- Prove2me | Theorems.hex_ca.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CarrierDimension_exists_cell
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension.exists_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:43:45.180612+00:00
-- url     : https://prove2.me/theorems/cadf4ed9-0088-54a5-afc0-00d20a843f27
-- title:
--   Carrier Dimension: exists cell
-- statement:
--   The Carrier Dimension construction uses the exists cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsCarrierDimensionLabel.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsCarrierDimensionLabel.lean#L15-L28

import Mathlib
import Definitions.hex_57.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_68.hex_d5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCutStatement
import Definitions.hex_e2.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellOfQuotientRadicalConeStatement
import Definitions.hex_8b.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellOfQuotientCellStatement
import Definitions.hex_bd.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierFunctionTwistedGaloisStatement
import Definitions.hex_38.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsCarrierDimensionLabel
import Theorems.hex_f6.hex_9c.Thm_GlobalTheory_PolFan_CarDim_exists_cell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension

theorem GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension.exists_cell {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O}
    {ψ : InvFun O} {X : Type}
    [AddCommGroup X] [Module O X] [Module.Finite O X] (hfan : IsPolyFanOn bar ψ X)
    {β : LinearMap.BilinForm ℤ X} (hβ : β ∈ balForms bar X) (hp : ∀ y, 0 ≤ β y y) :
    ∃ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ ∧ InRCone γ β := by sorry
