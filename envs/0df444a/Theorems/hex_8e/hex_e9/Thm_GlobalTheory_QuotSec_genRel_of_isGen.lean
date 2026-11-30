-- Prove2me | Theorems.hex_8e.hex_e9.Thm_GlobalTheory_QuotSec_genRel_of_isGen
-- name    : GlobalTheory.QuotSec.genRel_of_isGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:25.352236+00:00
-- url     : https://prove2.me/theorems/8ee9a0b4-021f-43d4-8462-978ba1c564c9
-- title:
--   Quot Sec: gen Rel of is Gen
-- statement:
--   The Quot Sec construction uses the gen Rel of is Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExists.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExists.lean#L46-L48

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.QuotSec
variable {X : Scheme.{0}}

theorem GlobalTheory.QuotSec.genRel_of_isGen (P Q : LB X) (α : LB.Gen (LB.div P Q)) (hα : α.IsGen) :
    GenRel P Q (fun p₁ q => α.s (p₁, q)) := by sorry
