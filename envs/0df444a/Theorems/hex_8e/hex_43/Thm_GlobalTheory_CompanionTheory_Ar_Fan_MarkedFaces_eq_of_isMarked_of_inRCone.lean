-- Prove2me | Theorems.hex_8e.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Fan_MarkedFaces_eq_of_isMarked_of_inRCone
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.MarkedFaces.eq_of_isMarked_of_inRCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:10:16.184284+00:00
-- url     : https://prove2.me/theorems/8e43454e-731a-5592-8ed8-4950dbb475ca
-- title:
--   Marked Faces: eq of is Marked of in RCone
-- statement:
--   The Marked Faces construction uses the eq of is Marked of in RCone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierLabelMarkedFaceBound.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierLabelMarkedFaceBound.lean#L69-L79

import Mathlib
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanMarkedFormUniqueInCell
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_da.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdBalancedFormMemCellConeStatement
import Definitions.hex_ae.hex_f6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdBalancedFormVanishesLowRankStatement
import Definitions.hex_a4.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierLabelMarkedFaceBound
import Theorems.hex_4b.hex_34.Thm_GlobalTheory_PolFan_Mark_eq_of_isMarked_of_inRCone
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.MarkedFaces

theorem GlobalTheory.CompanionTheory.Ar.Fan.MarkedFaces.eq_of_isMarked_of_inRCone : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ lab : InvFun O) (i : ℕ), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsCarrierDim bar q ψ lab → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (v : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ v → (∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone v β → lab.evalZ β ≤ ((i + 1 : ℕ) : ℝ)) → ∀ β β' : LinearMap.BilinForm ℤ X, IsMarked bar ψ lab i X β → IsMarked bar ψ lab i X β' → InRCone v β → InRCone v β' → β = β' := by sorry
