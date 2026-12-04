-- Prove2me | Theorems.hex_83.hex_21.Thm_GlobalTheory_T_eisenstein_cells_decomposition
-- name    : GlobalTheory.T.eisenstein_cells_decomposition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:01:00.278488+00:00
-- url     : https://prove2.me/theorems/832154c3-1e90-5cf9-83d1-6c4f0876a1f6
-- title:
--   T: eisenstein cells decomposition
-- statement:
--   The T construction uses the eisenstein cells decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecompositionStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecompositionStatement.lean#L10-L11

import Mathlib
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
import Definitions.hex_5b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecompositionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_cells_decomposition : PositivityTheory.GramSchwartzFunctions.EC.Bruhat → PositivityTheory.GramSchwartzFunctions.EC.RatPts → PositivityTheory.GramSchwartzFunctions.EC.PInv → PositivityTheory.GramSchwartzFunctions.EC.Term2 → PositivityTheory.GramSchwartzFunctions.EisCells := by sorry
