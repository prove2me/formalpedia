-- Prove2me | Theorems.hex_6c.hex_f9.Thm_P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
-- name    : P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:02:28.053928+00:00
-- url     : https://prove2.me/theorems/6cf9a4bf-aa10-5f7b-8948-0f9427d479e8
-- title:
--   P2 M Global Theory Field Size Capit sz mono  9e7e430587ff: P2 M Global Theory Field Size Capit sz mono  9e7e430587ff
-- statement:
--   The P2 M Global Theory Field Size Capit sz mono  9e7e430587ff construction uses the P2 M Global Theory Field Size Capit sz mono  9e7e430587ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFieldIdealsPrincipal.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFieldIdealsPrincipal.lean#L62-L65

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.Capit
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)

theorem P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff {F : IntermediateField ℚ ℂ} {a b a' b' : ℝ} (h : Sz F a b) (ha : a ≤ a') (hb : b ≤ b') :
    Sz F a' b' := by sorry

alias «GlobalTheory».«FieldSize».«Capit».«sz_mono'» := P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
