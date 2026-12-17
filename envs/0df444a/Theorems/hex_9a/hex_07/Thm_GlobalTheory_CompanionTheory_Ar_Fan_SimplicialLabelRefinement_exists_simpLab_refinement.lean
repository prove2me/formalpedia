-- Prove2me | Theorems.hex_9a.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Fan_SimplicialLabelRefinement_exists_simpLab_refinement
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement.exists_simpLab_refinement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:35.622958+00:00
-- url     : https://prove2.me/theorems/9a07a1a8-defc-5889-ac4c-4e01477da8fe
-- title:
--   Simplicial Label Refinement: exists simp Lab refinement
-- statement:
--   The Simplicial Label Refinement construction uses the exists simp Lab refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSimplicialLabelledRefinement.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSimplicialLabelledRefinement.lean#L16-L33

import Mathlib
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinement
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_e4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimplicialLabellingOfBarycentricStageZeroStatement
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_16.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsCarrierDimensionLabelStatement
import Definitions.hex_e0.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBoundedStatement
import Definitions.hex_69.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtensionStatement
import Definitions.hex_b4.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSimplicialLabelledRefinement
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_PolFan_exists_simpLab_refinement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement

theorem GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement.exists_simpLab_refinement : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → ∃ φ lab : InvFun O, IsPolyFan bar q φ ∧ IsTwG w0 φ ∧ IsTwG w0 lab ∧ SimpLab bar q φ lab ∧ Subordinate bar q φ ψ := by sorry
