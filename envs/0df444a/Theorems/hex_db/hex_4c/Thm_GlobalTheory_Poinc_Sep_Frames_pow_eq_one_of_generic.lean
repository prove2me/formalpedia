-- Prove2me | Theorems.hex_db.hex_4c.Thm_GlobalTheory_Poinc_Sep_Frames_pow_eq_one_of_generic
-- name    : GlobalTheory.Poinc.Sep.Frames.pow_eq_one_of_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:14.239149+00:00
-- url     : https://prove2.me/theorems/db4cba2a-fb80-57c8-87d0-7dfdc1434e7f
-- title:
--   Frames: pow eq one of generic
-- statement:
--   The Frames construction uses the pow eq one of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L110-L118

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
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
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.Poinc.Sep.Frames.pow_eq_one_of_generic (b : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ D.P.A) (n : ℕ)
    (h : (toUnit (TF (R := V) (FractionRing V)) ≫ b) ^ n = 1) : b ^ n = 1 := by sorry
