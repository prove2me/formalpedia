-- Prove2me | Theorems.hex_9a.hex_56.Thm_GlobalTheory_ContinuousRepresentationCoefficients_continuous_translate
-- name    : GlobalTheory.ContinuousRepresentationCoefficients.continuous_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:09:04.89791+00:00
-- url     : https://prove2.me/theorems/9a56a1f6-f164-5fc9-a015-5f55fbfa0f14
-- title:
--   Continuous Representation Coefficients: continuous translate
-- statement:
--   The Continuous Representation Coefficients construction uses the continuous translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCoeffOfSeparating.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCoeffOfSeparating.lean#L22-L38

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCoeffOfSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ContinuousRepresentationCoefficients

theorem GlobalTheory.ContinuousRepresentationCoefficients.continuous_translate {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E]
    {a : ℕ} (φ : GlobalTheory.CuspRep.Sm E a) (g : GlobalTheory.CuspRep.GA E a) :
    Continuous fun k : GlobalTheory.CuspRep.Kinf E a =>
      ((GlobalTheory.CuspRep.cptRep E a k φ : GlobalTheory.CuspRep.Sm E a) : GlobalTheory.CuspRep.GA E a → ℂ) g := by sorry
