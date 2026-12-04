-- Prove2me | Theorems.hex_b2.hex_67.Thm_GlobalTheory_PsCo_PcdConjLow_sum_sqNorm_column_unitary_mul
-- name    : GlobalTheory.PsCo.PcdConjLow.sum_sqNorm_column_unitary_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:47:56.492996+00:00
-- url     : https://prove2.me/theorems/b267dfaa-f914-5239-acbf-472c34c9bcf7
-- title:
--   Pcd Conj Low: sum sq Norm column unitary mul
-- statement:
--   The Pcd Conj Low construction uses the sum sq Norm column unitary mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L238-L242

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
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

theorem GlobalTheory.PsCo.PcdConjLow.sum_sqNorm_column_unitary_mul (u M : Matrix (Fin n) (Fin n) ℂ) (hu : star u * u = 1) (j : Fin n) :
    ∑ i, ‖(u * M) i j‖ ^ 2 = ∑ i, ‖M i j‖ ^ 2 := by sorry
