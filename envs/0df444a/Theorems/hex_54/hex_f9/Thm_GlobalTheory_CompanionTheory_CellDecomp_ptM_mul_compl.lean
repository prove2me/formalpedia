-- Prove2me | Theorems.hex_54.hex_f9.Thm_GlobalTheory_CompanionTheory_CellDecomp_ptM_mul_compl
-- name    : GlobalTheory.CompanionTheory.CellDecomp.ptM_mul_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:50.453479+00:00
-- url     : https://prove2.me/theorems/54f917fe-bcf3-5cb0-b002-7a3863f8f2eb
-- title:
--   Cell Decomp: pt M mul compl
-- statement:
--   The Cell Decomp construction uses the pt M mul compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L57-L68

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellDecomp
variable {R m : Type} [CommRing R] [Fintype m] [DecidableEq m]

theorem GlobalTheory.CompanionTheory.CellDecomp.ptM_mul_compl {e : R} (he : e * e = e) (he' : (1 - e) * (1 - e) = 1 - e) (M N : Matrix m m R) :
    ptM e he M * ptM (1 - e) he' N = e • M + (1 - e) • N ∧ ptM (1 - e) he' N * ptM e he M = e • M + (1 - e) • N := by sorry
