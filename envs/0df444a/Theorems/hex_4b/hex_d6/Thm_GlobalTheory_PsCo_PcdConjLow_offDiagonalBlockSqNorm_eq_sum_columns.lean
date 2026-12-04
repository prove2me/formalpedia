-- Prove2me | Theorems.hex_4b.hex_d6.Thm_GlobalTheory_PsCo_PcdConjLow_offDiagonalBlockSqNorm_eq_sum_columns
-- name    : GlobalTheory.PsCo.PcdConjLow.offDiagonalBlockSqNorm_eq_sum_columns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:02:16.953828+00:00
-- url     : https://prove2.me/theorems/4bd63c80-57b0-53eb-9e8c-e5527a595424
-- title:
--   Pcd Conj Low: off Diagonal Block Sq Norm eq sum columns
-- statement:
--   The Pcd Conj Low construction uses the off Diagonal Block Sq Norm eq sum columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L244-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L244-L253

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.offDiagonalBlockSqNorm_eq_sum_columns (g : Matrix (Fin n) (Fin n) ℂ) :
    rM ε g = ∑ j, if ε j = false then ∑ i, ‖(Matrix.of fun a b => if ε a = true then g a b else 0) i j‖ ^ 2 else 0 := by sorry
