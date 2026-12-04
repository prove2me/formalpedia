-- Prove2me | Theorems.hex_b4.hex_7b.Thm_GlobalTheory_PullCalcTest_sabMap_ext
-- name    : GlobalTheory.PullCalcTest.sabMap_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:21:02.6156+00:00
-- url     : https://prove2.me/theorems/b47b9217-cfe1-52de-90ee-b5df7ef58d70
-- title:
--   Pull Calc Test: sab Map ext
-- statement:
--   The Pull Calc Test construction uses the sab Map ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotIsProjOverAffineLine.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotIsProjOverAffineLine.lean#L43-L48

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullCalcTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' S'' : Scheme.{0}}

theorem GlobalTheory.PullCalcTest.sabMap_ext {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m n : SABMap t' t f) (h : m.φ = n.φ) : m = n := by sorry
