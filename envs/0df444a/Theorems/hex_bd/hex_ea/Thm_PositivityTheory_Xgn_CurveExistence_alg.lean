-- Prove2me | Theorems.hex_bd.hex_ea.Thm_PositivityTheory_Xgn_CurveExistence_alg
-- name    : PositivityTheory.Xgn.CurveExistence.alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:33.615065+00:00
-- url     : https://prove2.me/theorems/bdea2692-7490-52df-ae91-327fd0f3e8af
-- title:
--   Curve Existence: alg
-- statement:
--   The Curve Existence construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L15-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L15-L91

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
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

theorem PositivityTheory.Xgn.CurveExistence.alg (O B S D : Type) [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (m : Ideal B) [hm : m.IsMaximal] [CommRing S] [Algebra B S] [IsLocalization.AtPrime S m]
    [CommRing D] [IsDomain D] (π : S →+* D) (hπ : Function.Surjective π) (hd : ringKrullDim D = 1)
    (h0 : ∀ o ∈ maximalIdeal O, π (algebraMap B S (algebraMap O B o)) = 0) :
    ∃ (_ : Algebra (ResidueField O) (FractionRing D)),
      (∀ o, algebraMap (ResidueField O) (FractionRing D) (residue O o) =
        algebraMap D (FractionRing D) (π (algebraMap B S (algebraMap O B o)))) ∧
      (⊤ : IntermediateField (ResidueField O) (FractionRing D)).FG ∧
      Algebra.trdeg (ResidueField O) (FractionRing D) = 1 := by sorry
