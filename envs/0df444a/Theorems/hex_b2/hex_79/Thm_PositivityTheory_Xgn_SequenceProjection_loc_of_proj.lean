-- Prove2me | Theorems.hex_b2.hex_79.Thm_PositivityTheory_Xgn_SequenceProjection_loc_of_proj
-- name    : PositivityTheory.Xgn.SequenceProjection.loc_of_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:10.528315+00:00
-- url     : https://prove2.me/theorems/b2797c5f-65d3-53c3-81ea-6337d8300343
-- title:
--   Sequence Projection: loc of proj
-- statement:
--   The Sequence Projection construction uses the loc of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceProjectionExists.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceProjectionExists.lean#L85-L93

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
  {V : Type} [AddCommGroup V] [Module Ω V] [Module R V] [IsScalarTower R Ω V]

theorem PositivityTheory.Xgn.SequenceProjection.loc_of_proj (hinj : Function.Injective (algebraMap R Ω)) (M : Submodule R V) [Module.Projective R M]
    (P : Ideal R) [P.IsPrime] : Module.Projective (locAt Ω P) (Submodule.span (locAt Ω P) (M : Set V)) := by sorry
