-- Prove2me | Theorems.hex_80.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CellFaces_isCell_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CellFaces.isCell_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:13:32.958922+00:00
-- url     : https://prove2.me/theorems/80727988-7406-5170-91b6-89330f3fb28d
-- title:
--   Cell Faces: is Cell comp
-- statement:
--   The Cell Faces construction uses the is Cell comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCut.lean#L103-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCut.lean#L103-L236

import Mathlib
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_90.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCut
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_PolFan_FaceCutCell_isCell_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.CellFaces
variable {O : Type} [CommRing O] {bar : O → O} {ψ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.CellFaces.isCell_comp : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (ψ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], IsPolyFanOn bar ψ X → Dominates bar X → ∀ (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsCell bar ψ γ → IsFaceCut γ s h → IsCell bar ψ (fun i => γ (s i)) := by sorry
