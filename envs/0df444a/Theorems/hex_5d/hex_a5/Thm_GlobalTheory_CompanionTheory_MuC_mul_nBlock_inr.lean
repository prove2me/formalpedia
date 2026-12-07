-- Prove2me | Theorems.hex_5d.hex_a5.Thm_GlobalTheory_CompanionTheory_MuC_mul_nBlock_inr
-- name    : GlobalTheory.CompanionTheory.MuC.mul_nBlock_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:19:55.715665+00:00
-- url     : https://prove2.me/theorems/5da52516-861a-5c46-aa48-4b0746c442b2
-- title:
--   Mu C: mul n Block inr
-- statement:
--   The Mu C construction uses the mul n Block inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulNBlockInr.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulNBlockInr.lean#L21-L28

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_46.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulNBlockInr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.MuC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuC
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.MuC.mul_nBlock_inr {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + n)) (Fin (n + n)) R)
    (y : Matrix (Fin n) (Fin n) R) (i : Fin (n + n)) (j : Fin n) :
    (A * blk4 1 y 0 1) i (finSumFinEquiv (Sum.inr j)) =
      ∑ k, A i (finSumFinEquiv (Sum.inl k)) * y k j + A i (finSumFinEquiv (Sum.inr j)) := by sorry
