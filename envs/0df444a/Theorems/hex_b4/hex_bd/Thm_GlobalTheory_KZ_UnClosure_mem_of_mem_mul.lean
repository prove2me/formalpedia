-- Prove2me | Theorems.hex_b4.hex_bd.Thm_GlobalTheory_KZ_UnClosure_mem_of_mem_mul
-- name    : GlobalTheory.KZ.UnClosure.mem_of_mem_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:40.606069+00:00
-- url     : https://prove2.me/theorems/b4bd6359-c9bd-49e2-8f2d-132e367ff92c
-- title:
--   Un Closure: mem of mem mul
-- statement:
--   The Un Closure construction uses the mem of mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalPowerUnitsTowerClosureProperties.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalPowerUnitsTowerClosureProperties.lean#L40-L46

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnClosure
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.UnClosure.mem_of_mem_mul (X : Tower Ω ε) (m k : ℕ) (f : X.Kˣ) (hf : f ∈ X.Un (m * k)) : f ∈ X.Un m := by sorry
