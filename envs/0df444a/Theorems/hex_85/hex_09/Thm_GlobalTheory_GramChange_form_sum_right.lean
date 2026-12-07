-- Prove2me | Theorems.hex_85.hex_09.Thm_GlobalTheory_GramChange_form_sum_right
-- name    : GlobalTheory.GramChange.form_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:54:50.596716+00:00
-- url     : https://prove2.me/theorems/85092380-22b2-5c60-8046-a73c986605a0
-- title:
--   Gram Change: form sum right
-- statement:
--   The Gram Change construction uses the form sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMul.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMul.lean#L11-L21

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_75.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramDetEqNormSqBasisDetMul
import Theorems.hex_c0.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory GlobalTheory.GramChange
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem GlobalTheory.GramChange.form_sum_right (nm : HermFam F V) (σ : F →+* ℂ) {ι : Type} (s : Finset ι) (f : ι → V) (x : V) :
    nm.form σ x (∑ i ∈ s, f i) = ∑ i ∈ s, nm.form σ x (f i) := by sorry
