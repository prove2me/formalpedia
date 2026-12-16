-- Prove2me | Theorems.hex_84.hex_fe.Thm_GlobalTheory_Poinc_Sep_ConjPt_theta_transport
-- name    : GlobalTheory.Poinc.Sep.ConjPt.theta_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:54:57.011558+00:00
-- url     : https://prove2.me/theorems/84fe4ee2-4c10-53cf-93f0-88645e6245eb
-- title:
--   Conj Pt: theta transport
-- statement:
--   The Conj Pt construction uses the theta transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L667-L693
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L667-L693

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
open GlobalTheory.UT.SymFrame
open GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V} {K : Type} [Field K] {B : Over (Sp K)} [GrpObj B]

theorem GlobalTheory.Poinc.Sep.ConjPt.theta_transport {θ : Th D.P} (hθ : GenAll D.P θ) {s' : Sp K ⟶ Sp V} {p p' : B.left ⟶ D.P.A.left}
    (hp' : IsPullback p' B.hom D.P.A.hom s') (ω : LB.Gen (LB.LinComb D.P.L ![p', p] ![1, -1])) (hω : ω.IsGen) :
    ∃ c : Γ(Sp K, ⊤), ∀ (y : 𝟙_ (Over (Sp K)) ⟶ B) (z : (𝟙_ (Over (Sp K))).left) (J), Good D.P.L z J →
      sval θ (y.left ≫ p) z J * (val ω y.left z J).val =
        gs (𝟙_ (Over (Sp K))).hom z ⊤ c * sval θ (y.left ≫ p') z J := by sorry
