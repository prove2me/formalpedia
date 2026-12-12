-- Prove2me | Theorems.hex_da.hex_6c.Thm_GlobalTheory_Poinc_Sep_Frames_grep_cubProd
-- name    : GlobalTheory.Poinc.Sep.Frames.grep_cubProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:57:26.068438+00:00
-- url     : https://prove2.me/theorems/da6c7953-8e54-59ae-aad5-53f7d209cfe0
-- title:
--   Frames: grep cub Prod
-- statement:
--   The Frames construction uses the grep cub Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L178-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L178-L190

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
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
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.Poinc.Sep.Frames.grep_cubProd (c b : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ D.P.A) (n : ℕ) :
    SymFrame.GRep D.P.L (𝟙_ (Over (Spec (CommRingCat.of V))))
      (fun _ _ h => ∏ i ∈ Finset.range n, (h (c * b ^ i * b).left * (h (c * b ^ i).left)⁻¹ * (h (c * b).left)⁻¹ *
        (h (b ^ i * b).left)⁻¹ * h c.left * h (b ^ i).left * h b.left *
        (h (1 : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ D.P.A).left)⁻¹))
      (fun _ r z J => ∏ i ∈ Finset.range n, cubV D.cub z J (r ≫ c) (r ≫ b ^ i) (r ≫ b)) := by sorry
