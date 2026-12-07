-- Prove2me | Theorems.hex_c9.hex_46.Thm_GlobalTheory_CompanionTheory_CellDecomp_cell_alg
-- name    : GlobalTheory.CompanionTheory.CellDecomp.cell_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:52.626931+00:00
-- url     : https://prove2.me/theorems/c9464319-b744-5cb4-ba7c-9fb744ce70b7
-- title:
--   Cell Decomp: cell alg
-- statement:
--   The Cell Decomp construction uses the cell alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L141-L143

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CellDecomp.cell_alg {e : R} {c d y : Matrix (Fin n) (Fin n) R} (h : (e • c) * y = e • d) :
    e • (c * -y + d * 1) = 0 := by sorry
