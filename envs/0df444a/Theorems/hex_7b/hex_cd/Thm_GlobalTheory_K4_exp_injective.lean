-- Prove2me | Theorems.hex_7b.hex_cd.Thm_GlobalTheory_K4_exp_injective
-- name    : GlobalTheory.K4.exp_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:03:30.550835+00:00
-- url     : https://prove2.me/theorems/7bcd7eb4-5e39-56c8-ba99-d1ecd74ec8ec
-- title:
--   K4: exp injective
-- statement:
--   The K4 construction uses the exp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HahnPowOrderLeadingCoeff.lean#L98-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HahnPowOrderLeadingCoeff.lean#L98-L98

import Mathlib
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.exp_injective (X : Tower Ω ε) : Function.Injective X.exp := by sorry
