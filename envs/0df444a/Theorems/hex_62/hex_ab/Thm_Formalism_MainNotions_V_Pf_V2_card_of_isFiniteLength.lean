-- Prove2me | Theorems.hex_62.hex_ab.Thm_Formalism_MainNotions_V_Pf_V2_card_of_isFiniteLength
-- name    : Formalism.MainNotions.V.Pf.V2.card_of_isFiniteLength
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:05.742088+00:00
-- url     : https://prove2.me/theorems/62ab66e5-1bfe-48bd-bfcd-81081045514f
-- title:
--   V2: card of is Finite Length
-- statement:
--   The V2 construction uses the card of is Finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/CardOfIsFiniteLength.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/CardOfIsFiniteLength.lean#L43-L70

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]

theorem Formalism.MainNotions.V.Pf.V2.card_of_isFiniteLength {M : Type*} [AddCommGroup M] [Module O M]
    (h : IsFiniteLength O M) :
    Finite M ∧ ∃ n : ℕ, Module.length O M = n ∧ Nat.card M = Nat.card (ResidueField O) ^ n := by sorry
