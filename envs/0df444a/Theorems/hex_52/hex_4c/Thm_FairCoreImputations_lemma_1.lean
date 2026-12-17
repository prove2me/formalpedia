-- Prove2me | Theorems.hex_52.hex_4c.Thm_FairCoreImputations_lemma_1
-- name    : FairCoreImputations.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:58.889318+00:00
-- url     : https://prove2.me/theorems/524cef0b-580e-5fbc-856b-002b5886a52c
-- title:
--   Lemma 1 — a core imputation paying exactly the essential agents and overpaying exactly the subpar teams
-- statement:
--   There is a core imputation $p$ such that (1) an agent $q$ gets paid ($p_q>0$) if and only if $q$ is essential, and (2) a team $e\in E$ gets overpaid ($p_u+p_v>w_e$) if and only if $e$ is subpar.
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 1, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 1,
p. 11 (PDF 12): there is a core imputation in which (1) an agent gets paid if and only if it is
essential and (2) a team `e ∈ E` gets overpaid if and only if it is subpar. -/
theorem lemma_1 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    ∃ p ∈ core a, (∀ q, IsPaid p q ↔ IsEssential a q) ∧
      (∀ e ∈ edges a, IsOverpaid a p e ↔ IsSubparEdge a e) := by sorry

end FairCoreImputations
