-- Prove2me | Theorems.hex_b6.hex_bf.Thm_GlobalTheory_OrthSumGram_orth_sum_hasGram
-- name    : GlobalTheory.OrthSumGram.orth_sum_hasGram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:20:47.635135+00:00
-- url     : https://prove2.me/theorems/b6bf7a6b-cfa2-4398-ab77-25583d36014b
-- title:
--   Orth Sum Gram: orth sum has Gram
-- statement:
--   The Orth Sum Gram construction uses the orth sum has Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalMulVecApply.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalMulVecApply.lean#L21-L70

import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.OrthSumGram
open Matrix

theorem GlobalTheory.OrthSumGram.orth_sum_hasGram : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] (ι : Type) [Fintype ι] (N : (K →+* ℂ) → V → ℝ) (W : ι → Submodule K V), (∀ σ x, 0 ≤ N σ x) → iSupIndep W → ⨆ i, W i = ⊤ → (∀ i, HasGram (fun σ (x : W i) => N σ x)) → (∀ σ, ∀ f : ∀ i, W i, N σ (∑ i, (f i : V)) ^ 2 = ∑ i, N σ (f i) ^ 2) → HasGram N := by sorry
