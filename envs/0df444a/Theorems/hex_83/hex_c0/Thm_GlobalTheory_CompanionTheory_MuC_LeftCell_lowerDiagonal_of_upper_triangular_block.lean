-- Prove2me | Theorems.hex_83.hex_c0.Thm_GlobalTheory_CompanionTheory_MuC_LeftCell_lowerDiagonal_of_upper_triangular_block
-- name    : GlobalTheory.CompanionTheory.MuC.LeftCell.lowerDiagonal_of_upper_triangular_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:17.421593+00:00
-- url     : https://prove2.me/theorems/83c033d9-e201-588f-8492-df2a54a91a19
-- title:
--   Left Cell: lower Diagonal of upper triangular block
-- statement:
--   The Left Cell construction uses the lower Diagonal of upper triangular block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerDiagonalOfUpperTriangularBlock.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerDiagonalOfUpperTriangularBlock.lean#L22-L24

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_0b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerDiagonalOfUpperTriangularBlock
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CompanionTheory.MuC.LeftCell.lowerDiagonal_of_upper_triangular_block {a b d : Mx D p p} {q : G D p} (h : mat q = blk4 a b 0 d) : lowD q = d := by sorry
