-- Prove2me | Theorems.hex_95.hex_39.Thm_GlobalTheory_FormalPoint_exists_factor_level
-- name    : GlobalTheory.FormalPoint.exists_factor_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:15:24.691043+00:00
-- url     : https://prove2.me/theorems/95397c03-6bb4-52b4-834f-2a8e6d5d994e
-- title:
--   Formal Point: exists factor level
-- statement:
--   The Formal Point construction uses the exists factor level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L433-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L433-L441

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] (I : Ideal R) {S : Type} [CommRing S] (φ : R →+* S)

theorem GlobalTheory.FormalPoint.exists_factor_level {e : ℕ} {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of S))
    (σ : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (h : r ≫ spMap φ = σ ≫ thick R I e) :
    ∃ l, l ≫ adicLevelι (I.map φ) (e + 1) = r := by sorry
