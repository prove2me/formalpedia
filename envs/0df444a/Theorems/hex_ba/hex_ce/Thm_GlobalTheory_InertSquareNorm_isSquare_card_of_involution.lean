-- Prove2me | Theorems.hex_ba.hex_ce.Thm_GlobalTheory_InertSquareNorm_isSquare_card_of_involution
-- name    : GlobalTheory.InertSquareNorm.isSquare_card_of_involution
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:40:59.615048+00:00
-- url     : https://prove2.me/theorems/bace9bd3-05cc-4f05-a9d7-7d2fab35da7a
-- title:
--   Inert Square Norm: is Square card of involution
-- statement:
--   The Inert Square Norm construction uses the is Square card of involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSquareCardOfInvolution.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSquareCardOfInvolution.lean#L11-L39

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSquareCardOfInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertSquareNorm
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical

theorem GlobalTheory.InertSquareNorm.isSquare_card_of_involution {k : Type} [Field k] [Finite k] (s : k ≃+* k)
    (hs : ∀ x, s (s x) = x) (h1 : ∃ x, s x ≠ x) : IsSquare (Nat.card k) := by sorry
