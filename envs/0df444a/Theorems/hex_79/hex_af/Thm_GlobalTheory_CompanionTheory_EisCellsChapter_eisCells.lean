-- Prove2me | Theorems.hex_79.hex_af.Thm_GlobalTheory_CompanionTheory_EisCellsChapter_eisCells
-- name    : GlobalTheory.CompanionTheory.EisCellsChapter.eisCells
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:24:55.793978+00:00
-- url     : https://prove2.me/theorems/79af352e-8ce4-563a-b1d6-0b11f7a2c8f0
-- title:
--   Eis Cells Chapter: eis Cells
-- statement:
--   The Eis Cells Chapter construction uses the eis Cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisCells.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisCells.lean#L21-L23

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
import Definitions.hex_5b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecompositionStatement
import Definitions.hex_88.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecompositionStatement
import Definitions.hex_d7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPointsStatement
import Definitions.hex_fe.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSiegelParabolicInvarianceStatement
import Definitions.hex_d9.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSecondTermFromPartsStatement
import Definitions.hex_89.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartzStatement
import Definitions.hex_78.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovarianceStatement
import Definitions.hex_a4.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishingStatement
import Definitions.hex_5e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTermStatement
import Definitions.hex_37.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvarianceStatement
import Definitions.hex_23.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCellsChapter

theorem GlobalTheory.CompanionTheory.EisCellsChapter.eisCells : PositivityTheory.GramSchwartzFunctions.EisCells := by sorry
