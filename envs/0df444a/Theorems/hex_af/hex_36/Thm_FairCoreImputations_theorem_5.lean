-- Prove2me | Theorems.hex_af.hex_36.Thm_FairCoreImputations_theorem_5
-- name    : FairCoreImputations.theorem_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:52.27808+00:00
-- url     : https://prove2.me/theorems/af365bb2-bcbf-5999-816a-249d95dd4033
-- title:
--   Theorem 5 — a team is fairly paid in every core imputation iff it is viable or essential
-- statement:
--   For every team $e=(u,v)\in E$: $e$ is always paid fairly ($p_u+p_v=w_e$ in every core imputation $p$) if and only if $e$ is viable or essential (contained in some maximum weight matching).
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 5, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 5,
p. 10 (PDF 11): for every team `e ∈ E`, `e` is always paid fairly (fairly paid in every core
imputation, Definition 8) if and only if `e` is viable or essential (Definition 7). -/
theorem theorem_5 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (e : U × V) (he : e ∈ edges a) :
    (∀ p ∈ core a, IsFairlyPaid a p e) ↔ (IsViableEdge a e ∨ IsEssentialEdge a e) := by sorry

end FairCoreImputations
