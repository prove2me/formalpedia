-- Prove2me | Theorems.hex_a1.hex_6c.Thm_NagataFactoriality_primeGenerated_closure_finset_of_primes
-- name    : NagataFactoriality.primeGenerated_closure_finset_of_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:58:15.62737+00:00
-- url     : https://prove2.me/theorems/a16c08be-05ad-51dc-a293-e6b990114119
-- title:
--   Nagata Factoriality: prime Generated closure finset of primes
-- statement:
--   The Nagata Factoriality construction uses the prime Generated closure finset of primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/NagataFactoriality/blob/9ebcfa77a4f7eab6fdb663e7f151ceeb48abdff7/NagataFactoriality/Nagata/Lemmas.lean#L69-L71
-- source:
--   https://github.com/Arthur742Ramos/NagataFactoriality/blob/9ebcfa77a4f7eab6fdb663e7f151ceeb48abdff7/NagataFactoriality/Nagata/Lemmas.lean#L69-L71

import Definitions.hex_dc.hex_21.Def_NagataFactoriality_Localization_Properties
import Definitions.hex_b1.hex_ed.Def_NagataFactoriality_Localization_IsLocalization
import Definitions.hex_38.hex_4e.Def_NagataFactoriality_Basic_UFD
import Definitions.hex_05.hex_74.Def_NagataFactoriality_Nagata_Lemmas
set_option autoImplicit false
open NagataFactoriality

theorem NagataFactoriality.primeGenerated_closure_finset_of_primes {α : Type*} [CommRing α] (s : Finset α)
    (hs : ∀ q ∈ s, Prime q) : PrimeGenerated (Submonoid.closure (↑s : Set α)) := by sorry
