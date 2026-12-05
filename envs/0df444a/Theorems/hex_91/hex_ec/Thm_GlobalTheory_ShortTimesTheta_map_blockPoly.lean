-- Prove2me | Theorems.hex_91.hex_ec.Thm_GlobalTheory_ShortTimesTheta_map_blockPoly
-- name    : GlobalTheory.ShortTimesTheta.map_blockPoly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:54:27.806137+00:00
-- url     : https://prove2.me/theorems/91ec9947-f4c1-50c8-bed5-25c67c469c80
-- title:
--   Short Times Theta: map block Poly
-- statement:
--   The Short Times Theta construction uses the map block Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortMulThetaMemSpan.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortMulThetaMemSpan.lean#L196-L199

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffMoreColumns
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsBetaUnitBlock
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValueStatement
import Definitions.hex_d8.hex_9e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BaseClassMove
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevel
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_07.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TotalDegreeLeOfRowDeg
import Definitions.hex_75.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortMulThetaMemSpan
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortTimesTheta
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.FormTies GlobalTheory.IndefiniteRowSideFullHecke.BlockLatticeAdmissibility
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShortTimesTheta.map_blockPoly {K K' : Type} [Field K] [Field K'] (f : K →+* K') {n m : ℕ} (P : MvPolynomial (LtN Dw n) K)
    (Q : MvPolynomial (LtN Dw m) K) :
    MvPolynomial.map f (blockPoly P Q) = blockPoly (MvPolynomial.map f P) (MvPolynomial.map f Q) := by sorry
