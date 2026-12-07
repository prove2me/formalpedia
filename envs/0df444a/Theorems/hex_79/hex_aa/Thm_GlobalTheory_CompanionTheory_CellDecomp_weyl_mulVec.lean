-- Prove2me | Theorems.hex_79.hex_aa.Thm_GlobalTheory_CompanionTheory_CellDecomp_weyl_mulVec
-- name    : GlobalTheory.CompanionTheory.CellDecomp.weyl_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:02.046255+00:00
-- url     : https://prove2.me/theorems/79aaa2c4-c588-5916-992e-611a26574258
-- title:
--   Cell Decomp: weyl mul Vec
-- statement:
--   The Cell Decomp construction uses the weyl mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L104-L112

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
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
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CellDecomp.weyl_mulVec (y : Fin (n + n) → R) (i : Fin n) :
    ((blk4 (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0).mulVec y) (finSumFinEquiv (Sum.inl i)) =
      y (finSumFinEquiv (Sum.inr i)) ∧
    ((blk4 (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0).mulVec y) (finSumFinEquiv (Sum.inr i)) =
      -y (finSumFinEquiv (Sum.inl i)) := by sorry
