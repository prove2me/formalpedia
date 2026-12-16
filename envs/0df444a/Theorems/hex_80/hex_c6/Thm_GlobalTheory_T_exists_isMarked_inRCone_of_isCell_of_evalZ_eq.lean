-- Prove2me | Theorems.hex_80.hex_c6.Thm_GlobalTheory_T_exists_isMarked_inRCone_of_isCell_of_evalZ_eq
-- name    : GlobalTheory.T.exists_isMarked_inRCone_of_isCell_of_evalZ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:24:47.819311+00:00
-- url     : https://prove2.me/theorems/80c63053-bb14-597f-a2aa-a303a82051c7
-- title:
--   T: exists is Marked in RCone of is Cell of eval Z eq
-- statement:
--   The T construction uses the exists is Marked in RCone of is Cell of eval Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimFanCellExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimFanCellExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b7.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimFanCellExists
import Definitions.hex_01.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimFanCellExistsStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.T.exists_isMarked_inRCone_of_isCell_of_evalZ_eq : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ lab : InvFun O) (i : ℕ), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsCarrierDim bar q ψ lab → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (v : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ v → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone v β → lab.evalZ β = ((i + 1 : ℕ) : ℝ) → ∃ β₀ : LinearMap.BilinForm ℤ X, IsMarked bar ψ lab i X β₀ ∧ InRCone v β₀ := by sorry
