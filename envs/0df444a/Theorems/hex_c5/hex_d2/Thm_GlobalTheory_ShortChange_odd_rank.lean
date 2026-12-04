-- Prove2me | Theorems.hex_c5.hex_d2.Thm_GlobalTheory_ShortChange_odd_rank
-- name    : GlobalTheory.ShortChange.odd_rank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:27:01.298473+00:00
-- url     : https://prove2.me/theorems/c5d2dd0f-214a-50fd-9afd-59763381534e
-- title:
--   Short Change: odd rank
-- statement:
--   The Short Change construction uses the odd rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ShortRuleChangeOfCongr.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ShortRuleChangeOfCongr.lean#L48-L55

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_28.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FixesDatumOfCongAt
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaChangeOfRepRootOfUnityOfChartIndependenceStatement
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependentStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortRuleChangeOfCongr
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShortChange
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence GlobalTheory.ShortMove

theorem GlobalTheory.ShortChange.odd_rank {D : D7} (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) :
    Odd ((T.Q.Dw j).p + (T.Q.Dw j).q) := by sorry
