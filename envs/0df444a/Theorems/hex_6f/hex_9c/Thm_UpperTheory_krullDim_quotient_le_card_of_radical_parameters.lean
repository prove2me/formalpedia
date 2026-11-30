-- Prove2me | Theorems.hex_6f.hex_9c.Thm_UpperTheory_krullDim_quotient_le_card_of_radical_parameters
-- name    : UpperTheory.krullDim_quotient_le_card_of_radical_parameters
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:39.926387+00:00
-- url     : https://prove2.me/theorems/6f9ced8f-d773-52a5-b15c-596cb316ff87
-- title:
--   Upper Theory: krull Dim quotient le card of radical parameters
-- statement:
--   The Upper Theory construction uses the krull Dim quotient le card of radical parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/KrullDimQuotientLeCardOfRadicalParameters.lean#L5-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/KrullDimQuotientLeCardOfRadicalParameters.lean#L5-L44

import Mathlib
import Definitions.hex_f7.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_KrullDimQuotientLeCardOfRadicalParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.krullDim_quotient_le_card_of_radical_parameters :
    ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (q : Ideal B) (κ : Type) [Finite κ] (x : κ → B), (∀ k, x k ∈ maximalIdeal B) → (∀ p : Ideal B, p.IsPrime → q ≤ p → (∀ k, x k ∈ p) → maximalIdeal B ≤ p) → ringKrullDim (B ⧸ q) ≤ Nat.card κ := by sorry
