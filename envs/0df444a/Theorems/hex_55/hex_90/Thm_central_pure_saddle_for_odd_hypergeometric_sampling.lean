-- Prove2me | Theorems.hex_55.hex_90.Thm_central_pure_saddle_for_odd_hypergeometric_sampling
-- name    : central_pure_saddle_for_odd_hypergeometric_sampling
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:42:13.674345+00:00
-- url     : https://prove2.me/theorems/559034f7-c133-54d0-b8b2-2bce476d278f
-- title:
--   Central pure saddle in the odd hypergeometric sampling game
-- statement:
--   In the game with n=2h+1 positions, positive class size p and sample size k range from 1 to n−1. With the hypergeometric boundary payoff and complementary sizes identified, p=k=h is a pure saddle: neither player can improve by deviating alone.
-- source:
--   Formalized research result, inventory entry P05-02.

import Definitions.hex_cd.hex_10.Def_B66P0502
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open OddSampling

theorem central_pure_saddle_for_odd_hypergeometric_sampling (h p k : ℕ) (hp : 0<p) (hp' : p<2*h+1) (hk : 0<k) (hk' : k<2*h+1) : payoff (2*h+1) h k ≤ payoff (2*h+1) h h ∧ payoff (2*h+1) h h ≤ payoff (2*h+1) p h := by sorry
