-- Prove2me | Theorems.hex_b9.hex_a9.Thm_Prove2MeEkhadZeilbergerMostUnfairBet_leading_advantage
-- name    : Prove2MeEkhadZeilbergerMostUnfairBet.leading_advantage
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:06.617041+00:00
-- url     : https://prove2.me/theorems/b9a960fd-9844-5fe6-aef7-e5f67818325f
-- title:
--   The leading win-probability gap and every maximizing ordered pair
-- statement:
--   For q,k≥2 and each ordered pair A≠B, the gap P(A wins)−P(B wins), multiplied by √n, has a real limit at text length n→∞. Its upper bound is q^(k/2)/(2√π) times the sum of q^(-d) from d=1 through k−1. Equality holds exactly for the winning word with one endpoint mismatch against a constant losing word. [Original source](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/litt.html) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ekhad-zeilberger-unfair-bet/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ekhad-zeilberger-unfair-bet/REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ekhad-zeilberger-unfair-bet/FORMALIZATION.md)
-- source:
--   Shalosh B. Ekhad and Doron Zeilberger, original binary challenge and rankings, https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/litt.html

import Definitions.hex_c2.hex_a4.Def_Prove2MeEkhadZeilbergerMostUnfairBet

open Prove2MeEkhadZeilbergerMostUnfairBet

open scoped BigOperators

theorem Prove2MeEkhadZeilbergerMostUnfairBet.leading_advantage (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (A B : Word q k) (hAB : A ≠ B) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => Real.sqrt n * gap A B n) Filter.atTop (nhds L) ∧
      L ≤ optimum q k ∧ (L=optimum q k ↔ Maximizer A B) := by sorry
