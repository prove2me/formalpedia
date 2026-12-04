-- Prove2me | Theorems.hex_b6.hex_81.Thm_GlobalTheory_semiAbelian_hom_extends_uniquely_dvr
-- name    : GlobalTheory.semiAbelian_hom_extends_uniquely_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:09:49.042182+00:00
-- url     : https://prove2.me/theorems/b681b44e-cb77-5393-bc56-a4900cc59e2a
-- title:
--   Global Theory: semi Abelian hom extends uniquely dvr
-- statement:
--   The Global Theory construction uses the semi Abelian hom extends uniquely dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SemiAbelianHomExtendsUniquelyOverDvr.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SemiAbelianHomExtendsUniquelyOverDvr.lean#L12-L14

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueHomExtensionSemiAbelianDvr
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsOfIsOpenImmersion
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.semiAbelian_hom_extends_uniquely_dvr :
    (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) := by sorry
