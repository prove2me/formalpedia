-- Prove2me | Theorems.hex_cd.hex_00.Thm_GlobalTheory_isClosed_setOf_algEquiv_apply_eq
-- name    : GlobalTheory.isClosed_setOf_algEquiv_apply_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:56.6096+00:00
-- url     : https://prove2.me/theorems/cd0090a8-add9-5dbe-a4bb-c317500579d9
-- title:
--   Global Theory: is Closed set Of alg Equiv apply eq
-- statement:
--   The Global Theory construction uses the is Closed set Of alg Equiv apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphismExtensionUniform.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphismExtensionUniform.lean#L8-L25

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_7f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismExtensionUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.isClosed_setOf_algEquiv_apply_eq {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (a b : L) : IsClosed {g : L ≃ₐ[K] L | g a = b} := by sorry
