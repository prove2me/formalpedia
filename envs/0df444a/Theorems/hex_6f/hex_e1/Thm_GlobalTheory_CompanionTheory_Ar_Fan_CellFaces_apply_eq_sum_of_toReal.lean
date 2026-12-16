-- Prove2me | Theorems.hex_6f.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CellFaces_apply_eq_sum_of_toReal
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CellFaces.apply_eq_sum_of_toReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:34.580478+00:00
-- url     : https://prove2.me/theorems/6fe14016-2bf0-5eb6-9c2f-af25a992f640
-- title:
--   Cell Faces: apply eq sum of to Real
-- statement:
--   The Cell Faces construction uses the apply eq sum of to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCut.lean#L20-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCut.lean#L20-L63

import Mathlib
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_90.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCut
import Theorems.hex_65.hex_e9.Thm_GlobalTheory_PolFan_FaceCutCell_apply_eq_sum_of_toReal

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
omit [Module O X] [Module.Finite O X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.CellFaces.apply_eq_sum_of_toReal {m : ℕ} {β : LinearMap.BilinForm ℤ X} {u : Fin m → LinearMap.BilinForm ℤ X}
    {c : Fin m → ℝ} (hβ : toReal β = ∑ i, c i • toReal (u i)) (F : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) :
    (F β : ℝ) = ∑ i, c i * (F (u i) : ℝ) := by sorry
