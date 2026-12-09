-- Prove2me | Theorems.hex_61.hex_ad.Thm_GlobalTheory_CompanionTheory_EisUnfold_unfold2
-- name    : GlobalTheory.CompanionTheory.EisUnfold.unfold2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:00:30.045757+00:00
-- url     : https://prove2.me/theorems/61ad6feb-26dd-5b63-b446-989ac9dd4d62
-- title:
--   Eis Unfold: unfold2
-- statement:
--   The Eis Unfold construction uses the unfold2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinUnfoldingSecondTerm.lean#L19-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinUnfoldingSecondTerm.lean#L19-L84

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_e3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilActionBlockMatrixComponentsStatement
import Definitions.hex_a1.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockWeilActionThetaUnfoldingStatement
import Definitions.hex_02.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzLatticeSumBoundedStatement
import Definitions.hex_2e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneColumnJoinProductStatement
import Definitions.hex_47.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHermitianIntegralUnfoldingStatement
import Definitions.hex_9e.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumPartialFourierUnfoldingStatement
import Definitions.hex_a2.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfoldingStatement
import Definitions.hex_f4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold

theorem GlobalTheory.CompanionTheory.EisUnfold.unfold2 : Unfold2 := by sorry
