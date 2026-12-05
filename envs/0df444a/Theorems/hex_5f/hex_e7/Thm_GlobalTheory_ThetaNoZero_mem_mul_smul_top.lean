-- Prove2me | Theorems.hex_5f.hex_e7.Thm_GlobalTheory_ThetaNoZero_mem_mul_smul_top
-- name    : GlobalTheory.ThetaNoZero.mem_mul_smul_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:42:39.829461+00:00
-- url     : https://prove2.me/theorems/5fe7ff68-897e-52db-b2ef-aa5a463f94b5
-- title:
--   Theta No Zero: mem mul smul top
-- statement:
--   The Theta No Zero construction uses the mem mul smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaGeneratorReadingNeZeroAtFrame.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaGeneratorReadingNeZeroAtFrame.lean#L26-L36

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_b4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevelTranslateJetNeZeroStatement
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGeneratorReadingNeZeroAtFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNoZero

theorem GlobalTheory.ThetaNoZero.mem_mul_smul_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I J : Ideal R}
    (h : I ⊔ J = ⊤) {x : M} (hI : x ∈ I • (⊤ : Submodule R M)) (hJ : x ∈ J • (⊤ : Submodule R M)) :
    x ∈ (I * J) • (⊤ : Submodule R M) := by sorry
