-- Prove2me | Theorems.hex_cd.hex_df.Thm_GlobalTheory_CompanionTheory_MuC_LeftCell_isB_left
-- name    : GlobalTheory.CompanionTheory.MuC.LeftCell.isB_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:12.981712+00:00
-- url     : https://prove2.me/theorems/cddfcea1-8bc3-5943-86f1-dd3bfa88fb98
-- title:
--   Left Cell: is B left
-- statement:
--   The Left Cell construction uses the is B left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerDiagonalOfUpperTriangularBlock.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerDiagonalOfUpperTriangularBlock.lean#L60-L65

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_0b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerDiagonalOfUpperTriangularBlock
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuC GlobalTheory.CompanionTheory.MuC.LeftCell
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.MuC.LeftCell.isB_left : ∀ {D : D7} {p : ℕ} {e : AE D} {q g : G D p} (hq : q ∈ P D p) (x : hermS D p e),
    IsB e (q * g) x ↔ IsB e g x := by sorry
