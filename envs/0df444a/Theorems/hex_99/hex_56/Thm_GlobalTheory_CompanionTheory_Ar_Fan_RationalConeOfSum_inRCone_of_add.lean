-- Prove2me | Theorems.hex_99.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Fan_RationalConeOfSum_inRCone_of_add
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.RationalConeOfSum.inRCone_of_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:56:25.632318+00:00
-- url     : https://prove2.me/theorems/995625a7-3f74-5fc4-b0bb-33cce5ce6bf4
-- title:
--   Rational Cone Of Sum: in RCone of add
-- statement:
--   The Rational Cone Of Sum construction uses the in RCone of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdBalancedFormMemCellCone.lean#L14-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdBalancedFormMemCellCone.lean#L14-L82

import Mathlib
import Definitions.hex_c2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMField
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_e0.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceRestriction
import Definitions.hex_aa.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdBalancedFormMemCellCone
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_PolFan_Mark_FaceIn_inRCone_of_add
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory.PolFan.Mark.FaceIn
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.RationalConeOfSum

theorem GlobalTheory.CompanionTheory.Ar.Fan.RationalConeOfSum.inRCone_of_add : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O),
    CMOrd O bar → ∀ (q : ℕ) (ψ lab : InvFun O), IsPolyFan bar q ψ → IsCarrierDim bar q ψ lab → ∀ (X : Type)
    [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q →
    Dominates bar X → ∀ (m : ℕ) (v : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ v → ∀ β ∈ balForms bar X,
    (∀ y, 0 ≤ β y y) → InRCone v β → ∀ x ∈ balForms bar X, (∀ y, 0 ≤ x y y) →
    ψ.evalZ (β + x) = ψ.evalZ β + ψ.evalZ x → lab.evalZ (β + x) = lab.evalZ β → InRCone v x := by sorry
