-- Prove2me | Theorems.hex_bf.hex_2a.Thm_GlobalTheory_BcUnique_Deform_isSplit_graded
-- name    : GlobalTheory.BcUnique.Deform.isSplit_graded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:02.393275+00:00
-- url     : https://prove2.me/theorems/bf2a5829-3e21-52cc-9e25-1ccddf79ceae
-- title:
--   Deform: is Split graded
-- statement:
--   The Deform construction uses the is Split graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L219-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L219-L220

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}

theorem GlobalTheory.BcUnique.Deform.isSplit_graded (T : HermSeq A r s) : (graded T).IsSplit := by sorry
