-- Prove2me | Theorems.hex_49.hex_3b.Thm_BeyondLowerQuota_theorem_8_uqer_correct
-- name    : BeyondLowerQuota.theorem_8_uqer_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:38:21.689706+00:00
-- url     : https://prove2.me/theorems/493bd03e-5318-5f6f-8961-a5cda71dd400
-- title:
--   Theorem 8, correctness: UQER returns exhaustive JUQ committees
-- statement:
--   Let $(\mathbf A,k)$ be an instance. The Upper Quota Elimination Rule (UQER) starts from $W_0=C$ and, while $|W_j|\neq k$ and $W_j$ violates UQ, deletes a UQ violator with the fewest supporters; at the first step $j^*$ with $|W_{j^*}|=k$ or $W_{j^*}$ satisfying UQ it outputs a size-$k$ subset of $W_{j^*}$. Then
--
--   1. UQER returns at least one committee on $(\mathbf A,k)$, and
--   2. every committee $W$ that UQER can return (for every way of breaking ties) has $|W|=k$ and satisfies justified upper quota (JUQ).
--
--   This is the correctness half of Theorem 8; the other half is the polynomial-time implementation.
-- source:
--   A. Baychkov, M. Lackner, J. Maly, O. Nardi, J. Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, printed pp. 12–13, Theorem 8, Lemma 9 and the proof of Theorem 8

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

/-- The correctness part of Theorem 8 (arXiv:2606.19968v1): on every instance UQER returns at
least one committee, and every committee it can return has size exactly `k` and satisfies JUQ. -/
theorem theorem_8_uqer_correct (V C : Type) [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] (E : Election V C) :
    (∃ W, E.UQEROutcome W) ∧ ∀ W, E.UQEROutcome W → W.card = E.k ∧ E.JUQ W := by sorry

end BeyondLowerQuota
