-- Prove2me | Theorems.hex_b6.hex_a4.Thm_P2M_GlobalTheory_Dict_CoverFourier_zpow_congr__6b0c27af75a7
-- name    : P2M_GlobalTheory_Dict_CoverFourier_zpow_congr__6b0c27af75a7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:30:55.311336+00:00
-- url     : https://prove2.me/theorems/b6a48ea1-5bb9-5a08-b43f-63fca963473d
-- title:
--   P2 M Global Theory Dict Cover Fourier zpow congr  6b0c27af75a7: P2 M Global Theory Dict Cover Fourier zpow congr  6b0c27af75a7
-- statement:
--   The P2 M Global Theory Dict Cover Fourier zpow congr  6b0c27af75a7 construction uses the P2 M Global Theory Dict Cover Fourier zpow congr  6b0c27af75a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L254-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L254-L258

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.CoverFourier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {X : Data E r}

theorem P2M_GlobalTheory_Dict_CoverFourier_zpow_congr__6b0c27af75a7 {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) {a b : ℤ} (h : (m : ℤ) ∣ a - b) :
    z ^ a = z ^ b := by sorry

alias «GlobalTheory».«Dict».«CoverFourier».«zpow_congr'» := P2M_GlobalTheory_Dict_CoverFourier_zpow_congr__6b0c27af75a7
