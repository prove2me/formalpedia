-- Prove2me | Theorems.hex_ad.hex_05.Thm_StrictBoundedRuns_no_infinite_itinerary_of_hStar
-- name    : StrictBoundedRuns.no_infinite_itinerary_of_hStar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:43:19.9317+00:00
-- url     : https://prove2.me/theorems/ad05c13a-7704-5ddd-9f0a-26b532632819
-- title:
--   Under $H^\ast$ a native start admits no successful words of every length
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the word clock $\mathrm{wordClock}$, $\tau$, $H^\ast$ and the bound `TauLogBound` of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsTau`.
--
--   **Theorem.** Assume $H^\ast$ and let $x\equiv 9 \pmod{10}$. Then it is not the case that for every $n\in\mathbb{N}$ there is a word $w$ of length $n$ that is successful from $x$. Equivalently, successful itineraries from a native start have bounded length.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunRed.lean, sha256 6502e58dffb95d08ab9c6615404fd8e760c96f2901c3fddc613fe0c69c5c7551 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem no_infinite_itinerary_of_hStar.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_44.hex_88.Def_collatzStrictBoundedRunsTau

namespace StrictBoundedRuns

theorem no_infinite_itinerary_of_hStar
    (hH : HStar) {x : ℕ} (hx : Native x) :
    ¬ (∀ n : ℕ, ∃ w : List Letter,
      Successful w x ∧ w.length = n) := by sorry

end StrictBoundedRuns
