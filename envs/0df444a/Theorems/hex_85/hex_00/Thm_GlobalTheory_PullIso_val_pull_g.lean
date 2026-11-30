-- Prove2me | Theorems.hex_85.hex_00.Thm_GlobalTheory_PullIso_val_pull_g
-- name    : GlobalTheory.PullIso.val_pull_g
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:16.904806+00:00
-- url     : https://prove2.me/theorems/8500b443-1531-4326-809d-8bd492d1faf8
-- title:
--   Pull Iso: val pull g
-- statement:
--   The Pull Iso construction uses the val pull g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L92-L97

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.PullIso
open CubeValues SymmetricSemicharacter ComplexPoints
variable {X : Scheme.{0}}

theorem GlobalTheory.PullIso.val_pull_g {Y : Scheme.{0}} (x : Sp ℂ ⟶ X) (L : LB Y) (f : X ⟶ Y) (J J' : PUnit → L.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ (L.pull f).U J) (h' : ⊤ ≤ x ⁻¹ᵁ (L.pull f).U J') :
    valAt' x ((L.pull f).U J ⊓ (L.pull f).U J') ((L.pull f).g J J').val =
      valAt' (x ≫ f) (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g _ _).val := by sorry
