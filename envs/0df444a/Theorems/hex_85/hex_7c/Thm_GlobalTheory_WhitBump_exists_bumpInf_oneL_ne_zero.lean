-- Prove2me | Theorems.hex_85.hex_7c.Thm_GlobalTheory_WhitBump_exists_bumpInf_oneL_ne_zero
-- name    : GlobalTheory.WhitBump.exists_bumpInf_oneL_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:13.808075+00:00
-- url     : https://prove2.me/theorems/857c63e0-e977-5947-a257-cd8bb38aac49
-- title:
--   Whit Bump: exists bump Inf one L ne zero
-- statement:
--   The Whit Bump construction uses the exists bump Inf one L ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerBumpArchimedeanFactorOneNeZero.lean#L48-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerBumpArchimedeanFactorOneNeZero.lean#L48-L108

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable {E} {n : ℕ}

theorem GlobalTheory.WhitBump.exists_bumpInf_oneL_ne_zero (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) :
    ∃ f : Lie E n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ invSet E n ∧
      bumpInf f (oneL E n) ≠ 0 := by sorry
