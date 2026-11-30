-- Prove2me | Theorems.hex_d0.hex_bd.Thm_GlobalTheory_diam_exists
-- name    : GlobalTheory.diam_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:45.740979+00:00
-- url     : https://prove2.me/theorems/d0bdbc45-d156-4d72-a2df-a2b3aacb13de
-- title:
--   Global Theory: diam exists
-- statement:
--   The Global Theory construction uses the diam exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDiamondMatrixGamma1Gamma0OfCoprime.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDiamondMatrixGamma1Gamma0OfCoprime.lean#L8-L36

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_87.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprime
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
open GlobalTheory

theorem GlobalTheory.diam_exists : ∀ (N l d : ℕ), 0 < N → Nat.Coprime N l → Nat.Coprime d N → ∃ γ : SL(2, ℤ), IsDiam N l d γ := by sorry
