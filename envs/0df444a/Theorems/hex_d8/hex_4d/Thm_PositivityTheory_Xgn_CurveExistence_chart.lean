-- Prove2me | Theorems.hex_d8.hex_4d.Thm_PositivityTheory_Xgn_CurveExistence_chart
-- name    : PositivityTheory.Xgn.CurveExistence.chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:26.131428+00:00
-- url     : https://prove2.me/theorems/d84d4428-ff28-578d-a074-4cd44d31b482
-- title:
--   Curve Existence: chart
-- statement:
--   The Curve Existence construction uses the chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L93-L120

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CurveExistence
open IsLocalRing

theorem PositivityTheory.Xgn.CurveExistence.chart {X : Scheme.{0}} {O : Type} [CommRing O] [IsLocalRing O] (s : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType s] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ β : O →+* X.presheaf.stalk x, X.fromSpecStalk x ≫ s = Spec.map (CommRingCat.ofHom β) ∧
      ∀ (D : Type) [CommRing D] [IsDomain D] (π : X.presheaf.stalk x →+* D), Function.Surjective π →
        ringKrullDim D = 1 → (∀ o ∈ maximalIdeal O, π (β o) = 0) →
        ∃ (_ : Algebra (ResidueField O) (FractionRing D)),
          (∀ o, algebraMap (ResidueField O) (FractionRing D) (residue O o) =
            algebraMap D (FractionRing D) (π (β o))) ∧
          (⊤ : IntermediateField (ResidueField O) (FractionRing D)).FG ∧
          Algebra.trdeg (ResidueField O) (FractionRing D) = 1 := by sorry
