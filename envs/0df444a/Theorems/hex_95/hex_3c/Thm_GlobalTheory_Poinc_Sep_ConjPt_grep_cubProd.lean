-- Prove2me | Theorems.hex_95.hex_3c.Thm_GlobalTheory_Poinc_Sep_ConjPt_grep_cubProd
-- name    : GlobalTheory.Poinc.Sep.ConjPt.grep_cubProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:31.32043+00:00
-- url     : https://prove2.me/theorems/953c4d3c-a6b5-5c65-b643-5eb712c41ff1
-- title:
--   Conj Pt: grep cub Prod
-- statement:
--   The Conj Pt construction uses the grep cub Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L262-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L262-L277

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_da.hex_6c.Thm_GlobalTheory_Poinc_Sep_Frames_grep_cubProd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.Poinc.Sep.ConjPt.grep_cubProd {Y : Over (Sp V)} (c b : Y ⟶ D.P.A) (n : ℕ) :
    GRep D.P.L Y
      (fun _ _ h => h (c * b ^ n).left * (h (b ^ n).left)⁻¹ * (h c.left)⁻¹ * h (1 : Y ⟶ D.P.A).left *
        ((h (c * b).left)⁻¹ * h c.left * h b.left * (h (1 : Y ⟶ D.P.A).left)⁻¹) ^ n)
      (fun _ r z J => ∏ i ∈ Finset.range n, cubV D.cub z J (r ≫ c) (r ≫ b ^ i) (r ≫ b)) := by sorry
