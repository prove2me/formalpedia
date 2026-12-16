-- Prove2me | Theorems.hex_69.hex_d2.Thm_GlobalTheory_T_cell_face_of_face_cut
-- name    : GlobalTheory.T.cell_face_of_face_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:33:57.618523+00:00
-- url     : https://prove2.me/theorems/69d2df57-6cae-5caa-a5b6-ab647016e8ca
-- title:
--   T: cell face of face cut
-- statement:
--   The T construction uses the cell face of face cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCutStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCutStatement.lean#L9-L10

import Mathlib
import Definitions.hex_90.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCut
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_68.hex_d5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCutStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cell_face_of_face_cut : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (ψ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], IsPolyFanOn bar ψ X → Dominates bar X → ∀ (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsCell bar ψ γ → IsFaceCut γ s h → IsCell bar ψ (fun i => γ (s i)) := by sorry
