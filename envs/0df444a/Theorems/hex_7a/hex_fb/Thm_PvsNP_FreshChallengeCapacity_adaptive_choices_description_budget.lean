-- Prove2me | Theorems.hex_7a.hex_fb.Thm_PvsNP_FreshChallengeCapacity_adaptive_choices_description_budget
-- name    : PvsNP.FreshChallengeCapacity.adaptive_choices_description_budget
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:05:06.55916+00:00
-- url     : https://prove2.me/theorems/7afb0424-9167-44fe-806a-d1a05d59c301
-- title:
--   Independent online choices consume an accepting description budget
-- statement:
--   Suppose at most 2^B accepted descriptions encode an arbitrary r-bit payload and q independent choices from an alphabet of at least 2^k symbols. The payload is recoverable and for each round its chosen symbol is distinguished by that round’s block when all earlier choices agree. Then r + kq is at most B, even if an encoded block depends on the earlier choices.
-- source:
--   One-way online state and accepting-description bounds for MCSP.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false

theorem PvsNP.FreshChallengeCapacity.adaptive_choices_description_budget {Choice Accepted View : Type}
    [Fintype Choice] [Fintype Accepted] {r q : ℕ}
    (encode : (Fin r → Bool) → (Fin q → Choice) → Accepted)
    (payload : Accepted → (Fin r → Bool))
    (observesPayload : ∀ (a : Fin r → Bool) (u : Fin q → Choice),
      payload (encode a u) = a)
    (block : Accepted → Fin q → View)
    (separates : ∀ (a : Fin r → Bool) (u v : Fin q → Choice) (i : Fin q),
      (∀ j : Fin q, j < i → u j = v j) →
      block (encode a u) i = block (encode a v) i → u i = v i)
    (k budget : ℕ) (choices : 2 ^ k ≤ Fintype.card Choice)
    (capacity : Fintype.card Accepted ≤ 2 ^ budget) : r + k*q ≤ budget := by sorry
