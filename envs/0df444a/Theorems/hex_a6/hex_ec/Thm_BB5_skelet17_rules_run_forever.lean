-- Prove2me | Theorems.hex_a6.hex_ec.Thm_BB5_skelet17_rules_run_forever
-- name    : BB5.skelet17_rules_run_forever
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-09T16:45:45.78151+00:00
-- url     : https://prove2.me/theorems/a6ec8e7c-5d9e-59b6-a771-ecdbf3b80a11
-- title:
--   Skelet #17: the abstract Increment/Zero/Overflow system runs forever
-- statement:
--   Consider the abstract rewriting system `BB5.Skelet17Rules.Step` on states $(x, xs) \in \mathbb{N} \times \mathbb{N}^{*}$. A macro step is an Increment, a Zero, or an Overflow followed by a Zero, in each case followed by TryHalve; the rules are spelled out in the definition `BB5_Skelet17_Rules`. The claim is that this system runs forever from $(1, [4,2,0])$: there is a sequence of states $f(0), f(1), f(2), \dots$ with
--
--   $$f(0) = (1, [4, 2, 0]), \qquad f(n) \to f(n+1) \ \text{ for every } n.$$
--
--   This is the combinatorial heart of the non-halting proof of the sporadic machine Skelet #17, the last 5-state machine whose non-halting was settled. Via the encoding $(x+1, xs) \mapsto \mathrm{lower}(x :: xs)$, every macro step is realised by at least one step of the machine, and the blank tape reaches the encoding of $(1,[4,2,0])$ after 205 steps. So this statement implies that Skelet #17 never halts. In Coq-BB5 it is proved by tracking a Gray-code counter in the parities of the list entries (levels 3–7 of `BB5_Skelet17.v`).
-- source:
--   Coq-BB5, CoqBB5/BB5/BB5_Skelet17.v (levels 3-7: Sk_closed, Base_1_spec), https://github.com/ccz181078/Coq-BB5; bbchallenge Collaboration, arXiv:2509.12337, Section 5 (Skelet #17); Chris Xu, "Skelet #17" analysis

import Mathlib
import Definitions.hex_40.hex_d4.Def_BB5_Skelet17_Rules

namespace BB5

theorem skelet17_rules_run_forever :
    ∃ f : ℕ → Skelet17Rules.State, f 0 = (1, [4, 2, 0]) ∧
      ∀ n, Skelet17Rules.Step (f n) (f (n + 1)) := by
  sorry

end BB5
