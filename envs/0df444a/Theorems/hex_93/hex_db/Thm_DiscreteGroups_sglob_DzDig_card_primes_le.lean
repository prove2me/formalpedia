-- Prove2me | Theorems.hex_93.hex_db.Thm_DiscreteGroups_sglob_DzDig_card_primes_le
-- name    : DiscreteGroups.sglob.DzDig.card_primes_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:45.424905+00:00
-- url     : https://prove2.me/theorems/93db516a-acba-54e7-8d4e-ae5213c32e6e
-- title:
--   Dz Dig: card primes le
-- statement:
--   The Dz Dig construction uses the card primes le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L7-L23

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset

theorem DiscreteGroups.sglob.DzDig.card_primes_le {s : Finset ℕ} {a : ℕ} (hs : ∀ q ∈ s, q.Prime) (ha : ∀ q ∈ s, q ≤ a)
    (h2 : 2 ≤ a) : 2 * #s ≤ a + 1 := by sorry
