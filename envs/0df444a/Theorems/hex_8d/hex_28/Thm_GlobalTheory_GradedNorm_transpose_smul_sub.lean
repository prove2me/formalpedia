-- Prove2me | Theorems.hex_8d.hex_28.Thm_GlobalTheory_GradedNorm_transpose_smul_sub
-- name    : GlobalTheory.GradedNorm.transpose_smul_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:28.425692+00:00
-- url     : https://prove2.me/theorems/8d284bce-30b8-56b9-b8be-fd500a407044
-- title:
--   Graded Norm: transpose smul sub
-- statement:
--   The Graded Norm construction uses the transpose smul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidef.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidef.lean#L45-L46

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet

theorem GlobalTheory.GradedNorm.transpose_smul_sub {n : ℕ} (a : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) : (a • X - Y)ᵀ = a • Xᵀ - Yᵀ := by sorry
