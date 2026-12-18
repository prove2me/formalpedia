-- Prove2me | Theorems.hex_5b.hex_45.Thm_GlobalTheory_Poinc_Sep_ClassSumFun_eStd_sub_right
-- name    : GlobalTheory.Poinc.Sep.ClassSumFun.eStd_sub_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:50:41.282756+00:00
-- url     : https://prove2.me/theorems/5b454e0a-26a7-5ece-904b-02f588892a5e
-- title:
--   Class Sum Fun: e Std sub right
-- statement:
--   The Class Sum Fun construction uses the e Std sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveRootMap.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveRootMap.lean#L114-L117

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLabStatement
import Definitions.hex_50.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTorusTranslatesTwistedSumsStatement
import Definitions.hex_d3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveLabelHomLatticeModLevelThetaMemberStatement
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveRootMap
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ClassSumFun

theorem GlobalTheory.Poinc.Sep.ClassSumFun.eStd_sub_right (g m : ℕ) (x a b : Fin g ⊕ Fin g → ZMod m) :
    eStd g m x (a - b) = eStd g m x a - eStd g m x b := by sorry
