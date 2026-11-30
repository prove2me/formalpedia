-- Prove2me | Theorems.hex_be.hex_6b.Thm_GlobalTheory_CyclotomicQExpansion_eOm_add
-- name    : GlobalTheory.CyclotomicQExpansion.eOm_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:36:33.72267+00:00
-- url     : https://prove2.me/theorems/be6b7765-9150-44a0-b01d-9ab30364349a
-- title:
--   Cyclotomic QExpansion: e Om add
-- statement:
--   The Cyclotomic QExpansion construction uses the e Om add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L37-L40

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)

theorem GlobalTheory.CyclotomicQExpansion.eOm_add (x y : ℚ) : eOm ε (x + y) = eOm ε x * eOm ε y := by sorry
