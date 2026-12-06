-- Prove2me | Theorems.hex_87.hex_5f.Thm_Kyprianou_Ch09_Games_gameSaddleVerificationOriginalFalse
-- name    : Kyprianou.Ch09.Games.gameSaddleVerificationOriginalFalse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:06.308485+00:00
-- url     : https://prove2.me/theorems/875fb1de-d3ae-513a-917e-73b0d07cd37a
-- title:
--   Counterexample to the uncorrected Dynkin-game verification proposition
-- statement:
--   The uncorrected verification proposition fails on a singleton carrying the zero Lévy process, at zero discount. The maximizing candidate never stops, the minimizing candidate stops immediately, the lower payoff and terminal payoff are zero, and both the candidate and upper payoff are 2.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib
import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

open Kyprianou.Ch09

theorem Kyprianou.Ch09.Games.gameSaddleVerificationOriginalFalse :
    ¬ Kyprianou.Ch09.gameSaddleVerification := by sorry
