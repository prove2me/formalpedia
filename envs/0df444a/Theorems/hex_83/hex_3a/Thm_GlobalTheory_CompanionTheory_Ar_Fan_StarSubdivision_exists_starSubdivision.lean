-- Prove2me | Theorems.hex_83.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarSubdivision_exists_starSubdivision
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision.exists_starSubdivision
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:56:34.303315+00:00
-- url     : https://prove2.me/theorems/833a5dd9-a3dd-5cf6-b478-629251f6a45e
-- title:
--   Star Subdivision: exists star Subdivision
-- statement:
--   The Star Subdivision construction uses the exists star Subdivision property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivision.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivision.lean#L23-L58

import Mathlib
import Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_31.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGaloisStatement
import Definitions.hex_b0.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StrictStarFunctionBoundsStatement
import Definitions.hex_29.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionLinearOnCellStatement
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfClausesStatement
import Definitions.hex_5f.hex_a9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarIntegralValuesPolyhedralStatement
import Definitions.hex_00.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivision
import Theorems.hex_08.hex_9c.Thm_GlobalTheory_PolFan_exists_starSubdivision

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision.exists_starSubdivision : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ w : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → IsTwG w0 w → IsCentreSet bar q ψ w → ∃ ψ' : InvFun O, IsPolyFan bar q ψ' ∧ IsTwG w0 ψ' ∧ Subordinate bar q ψ' ψ ∧ IsStarOf bar q ψ w ψ' := by sorry
