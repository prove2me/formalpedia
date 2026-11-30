-- Prove2me | Theorems.hex_b7.hex_f4.Thm_GlobalTheory_exists_isRes
-- name    : GlobalTheory.exists_isRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:12.446244+00:00
-- url     : https://prove2.me/theorems/b7f470cf-9563-50c8-8d59-f7940b43c4d9
-- title:
--   Global Theory: exists is Res
-- statement:
--   The Global Theory construction uses the exists is Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaurentConstantTermFormFunctionField.lean#L80-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaurentConstantTermFormFunctionField.lean#L80-L121

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_e4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaurentConstantTermFormFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory
open KaehlerDifferential

theorem GlobalTheory.exists_isRes : ∀ (k : Type) [Field k] (F : Type) [Field F]
    [Algebra k F] (d : ℕ) (x : Fin (d + 1) → F),
    _root_.GlobalTheory.PD.IsPd k x → ∃ ρ : F →ₗ[k] k, _root_.GlobalTheory.PD.IsRes k x ρ := by sorry
