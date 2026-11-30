-- Prove2me | Theorems.hex_b7.hex_f2.Thm_GlobalTheory_KZ_BettiB_hs_codiscrete_neBot
-- name    : GlobalTheory.KZ.BettiB.hs_codiscrete_neBot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:34.243704+00:00
-- url     : https://prove2.me/theorems/b7f20a3d-5c6b-4364-948f-3c2ac1c88fc7
-- title:
--   Betti B: hs codiscrete ne Bot
-- statement:
--   The Betti B construction uses the hs codiscrete ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HsCodiscreteNeBot.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HsCodiscreteNeBot.lean#L37-L51

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.BettiB.hs_codiscrete_neBot : (Filter.codiscreteWithin Hs).NeBot := by sorry
