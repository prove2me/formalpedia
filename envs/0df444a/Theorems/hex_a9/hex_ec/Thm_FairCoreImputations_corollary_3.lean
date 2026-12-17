-- Prove2me | Theorems.hex_a9.hex_ec.Thm_FairCoreImputations_corollary_3
-- name    : FairCoreImputations.corollary_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:24.476488+00:00
-- url     : https://prove2.me/theorems/a9ec30a4-da1a-52dd-a5ae-3fe7e22f1cec
-- title:
--   Corollary 3 — in the leximin core imputation every essential agent has positive profit
-- statement:
--   If $p$ is the leximin core imputation, then $p_q>0$ for every essential agent $q$.
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 3, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 3,
p. 11 (PDF 12): in the leximin core imputation the profits of all essential agents are
positive. -/
theorem corollary_3 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (p : Payoff U V) (hp : IsLeximinCore a p) (q : U ⊕ V)
    (hq : IsEssential a q) :
    0 < profit p q := by sorry

end FairCoreImputations
