-- Prove2me | Theorems.hex_a0.hex_64.Thm_GlobalTheory_BcUnique_Deform_dGram_one_zero
-- name    : GlobalTheory.BcUnique.Deform.dGram_one_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:04.427387+00:00
-- url     : https://prove2.me/theorems/a064c4ee-00f4-5649-8455-7300466f7e6f
-- title:
--   Deform: d Gram one zero
-- statement:
--   The Deform construction uses the d Gram one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L48-L49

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
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
omit [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.BcUnique.Deform.dGram_one_zero (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (Q : Matrix l l ℂ) : dGram 1 0 H Q = H := by sorry
