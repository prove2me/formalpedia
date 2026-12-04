-- Prove2me | Theorems.hex_9a.hex_0b.Thm_GlobalTheory_ThetaClosure_exists_residue
-- name    : GlobalTheory.ThetaClosure.exists_residue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:39:30.476045+00:00
-- url     : https://prove2.me/theorems/9a0bd731-2cf3-5de8-abca-f6b1934829a4
-- title:
--   Theta Closure: exists residue
-- statement:
--   The Theta Closure construction uses the exists residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTraitSpecialisationOfMemClosureThetaPoints.lean#L35-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTraitSpecialisationOfMemClosureThetaPoints.lean#L35-L54

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDiscreteValuationRingOfMemClosureCBis
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfIsIntegralImageStatement
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ConeClosureArcOfIntegralImageReductionStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTraitSpecialisationOfMemClosureThetaPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosure
open GlobalTheory.ThetaCharts GlobalTheory.LevCover

theorem GlobalTheory.ThetaClosure.exists_residue {W C : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [NormedField C] [IsUltrametricDist C]
    [Algebra (FractionRing W) C] (h : CExt W (IsLocalRing.maximalIdeal W) C) :
    ∃ (S : ValuationSubring C) (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (res : S →+* κ) (j : W →+* S),
      (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) ∧ (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) ∧
      ∀ w, (j w : C) = algebraMap (FractionRing W) C (algebraMap W _ w) := by sorry
