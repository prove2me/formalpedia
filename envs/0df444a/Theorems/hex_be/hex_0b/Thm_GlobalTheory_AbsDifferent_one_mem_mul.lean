-- Prove2me | Theorems.hex_be.hex_0b.Thm_GlobalTheory_AbsDifferent_one_mem_mul
-- name    : GlobalTheory.AbsDifferent.one_mem_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:41.866488+00:00
-- url     : https://prove2.me/theorems/be0bae8b-aa92-5618-a7ab-834ce2f0b57b
-- title:
--   Abs Different: one mem mul
-- statement:
--   The Abs Different construction uses the one mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L213-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L213-L225

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)

theorem GlobalTheory.AbsDifferent.one_mem_mul : (1 : E) ∈ IsLocalization.coeSubmodule E (differentIdeal ℤ (𝓞 E)) *
    Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E) := by sorry
