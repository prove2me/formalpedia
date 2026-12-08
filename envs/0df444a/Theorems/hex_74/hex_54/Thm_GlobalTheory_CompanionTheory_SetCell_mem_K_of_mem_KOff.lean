-- Prove2me | Theorems.hex_74.hex_54.Thm_GlobalTheory_CompanionTheory_SetCell_mem_K_of_mem_KOff
-- name    : GlobalTheory.CompanionTheory.SetCell.mem_K_of_mem_KOff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:01:12.2674+00:00
-- url     : https://prove2.me/theorems/745466b2-f97e-5d58-bc1d-220339cfd496
-- title:
--   Set Cell: mem K of mem KOff
-- statement:
--   The Set Cell construction uses the mem K of mem KOff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NpowHalfAddHalf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NpowHalfAddHalf.lean#L20-L26

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_79.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightFunctionsExist
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_9b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRhoRight
import Definitions.hex_47.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NpowHalfAddHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SetCell
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.SetCell.mem_K_of_mem_KOff {S : Finset (Pl D)} {u : G D p} (hu : u ∈ KOff D p S) : u ∈ K D p := by sorry
