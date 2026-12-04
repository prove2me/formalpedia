-- Prove2me | Theorems.hex_72.hex_ab.Thm_GlobalTheory_CompanionTheory_CellFew_cell_iff
-- name    : GlobalTheory.CompanionTheory.CellFew.cell_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:01:02.064633+00:00
-- url     : https://prove2.me/theorems/72abcbd0-9608-55f9-b5df-df6678e49864
-- title:
--   Cell Few: cell iff
-- statement:
--   The Cell Few construction uses the cell iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L169-L173

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.CellFew.cell_iff {m : ℕ} {Ω : Fin m → Type} [∀ i, Field (Ω i)] (φ : ∀ i, AE D →+* Ω i) (e : AE D) (he2 : e * e = e)
    (hcrit : ∀ z : AE D, IsUnit (1 - e + e * z) ↔ ∀ i, φ i z ≠ 0) (M : Mx D p p) :
    IsUnit (Matrix.det ((1 - e) • (1 : Mx D p p) + e • M)) ↔ ∀ i, Matrix.det ((φ i).mapMatrix M) ≠ 0 := by sorry
