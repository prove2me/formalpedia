-- Prove2me | Theorems.hex_d6.hex_f0.Thm_GlobalTheory_MinorFrame_FockRowSub_rename_rowSub
-- name    : GlobalTheory.MinorFrame.FockRowSub.rename_rowSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:52:08.754056+00:00
-- url     : https://prove2.me/theorems/d6f017a9-1227-5156-88e0-a547ab5aff05
-- title:
--   Fock Row Sub: rename row Sub
-- statement:
--   The Fock Row Sub construction uses the rename row Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean#L33-L47

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_60.hex_11.Def_ReciprocityTheory_DualLattices_ConstantCoeffRowSubst
import Definitions.hex_34.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.MinorFrame GlobalTheory.MinorFrame.FockRowSub
variable {ι : Type} [Fintype ι] {a d : ℕ}

theorem GlobalTheory.MinorFrame.FockRowSub.rename_rowSub (κ : ι → Matrix (Fin d) (Fin d) ℂ) (P : Pol ι d a) :
    rename (varFlat ι d a) (rowSub κ P) = ReciprocityTheory.PGsh.rowSubst (bigMat κ) (rename (varFlat ι d a) P) := by sorry
