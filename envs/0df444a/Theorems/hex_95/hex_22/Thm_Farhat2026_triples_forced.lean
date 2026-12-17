-- Prove2me | Theorems.hex_95.hex_22.Thm_Farhat2026_triples_forced
-- name    : Farhat2026.triples_forced
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:01:02.308688+00:00
-- url     : https://prove2.me/theorems/95221821-1495-5746-ac5a-73f834cdade1
-- title:
--   Without copies, 3n goods and bundles of at least three goods force a perfect division into triples
-- statement:
--   If an allocation of 3n goods to n agents uses no extra copies and every agent receives at least three goods, then every agent receives exactly three goods and every good goes to exactly one agent.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 2 and Section 9, counting occurrences

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem triples_forced {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) (hc : copyCost A = 0) (h3 : ∀ a, 3 ≤ (A a).card)
    (hM : Fintype.card M = 3 * Fintype.card N) :
    (∀ a, (A a).card = 3) ∧ ∀ g, recipients A g = 1 := by
  sorry

end Farhat2026
