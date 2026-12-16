-- Prove2me | Theorems.hex_7a.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarFiniteCover_isStarOf_finite_cover
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarFiniteCover.isStarOf_finite_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:49:03.227847+00:00
-- url     : https://prove2.me/theorems/7a7cac00-973e-589c-874e-9f84f9c0cde8
-- title:
--   Star Finite Cover: is Star Of finite cover
-- statement:
--   The Star Finite Cover construction uses the is Star Of finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IsStarOfFiniteCover.lean#L32-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IsStarOfFiniteCover.lean#L32-L88

import Mathlib
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAut
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPointStatement
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_18.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfFiniteCover
import Theorems.hex_6c.hex_d7.Thm_GlobalTheory_PolFan_isStarOf_finite_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarFiniteCover

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarFiniteCover.isStarOf_finite_cover : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O),
    CMOrd O bar → ∀ (q : ℕ) (ψ w ψ' : InvFun O), IsPolyFan bar q ψ → IsCentreSet bar q ψ w → IsStarOf bar q ψ w ψ' →
    ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X],
    Module.finrank O X ≤ q → ∃ S : Set (LinearMap.BilinForm ℤ X), S.Finite ∧ ∀ B ∈ psdCone bar X,
      ∃ (e : X ≃ₗ[O] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell bar ψ' γ ∧
        (∀ i, γ i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i) := by sorry
