-- Prove2me | Theorems.hex_ac.hex_a2.Thm_BeyondLowerQuota_corollary_20_ejr_uq_dichotomy
-- name    : BeyondLowerQuota.corollary_20_ejr_uq_dichotomy
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:43.852672+00:00
-- url     : https://prove2.me/theorems/aca25857-134b-5c99-8679-b7138f84832e
-- title:
--   Corollary 20 — a small EJR+/UQ committee exists, and an exact EJR+/JUQ committee or a large EJR+/UQ set exists
-- statement:
--   On every instance: there is a committee $W_\le$ satisfying EJR+ and UQ with $|W_\le|\le k$. Additionally, one of the following holds: there is a committee $W_=$ satisfying EJR+ and JUQ with $|W_=|=k$; or there is a set of candidates $W_\ge$ satisfying EJR+ and UQ with $|W_\ge|\ge k$.
--
--   Differences from the source: none.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Corollary 20, printed p. 17 (PDF p. 18)

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Corollary 20** (arXiv:2606.19968v1, printed p. 17, PDF p. 18). There always exists a committee
`W_≤` satisfying EJR+ and UQ with `|W_≤| ≤ k`. Additionally, one of the following is always true:
* there exists a committee `W_=` satisfying EJR+ and JUQ with size exactly `|W_=| = k`;
* there exists a set of candidates `W_≥` satisfying EJR+ and UQ with size `|W_≥| ≥ k`. -/
theorem corollary_20_ejr_uq_dichotomy (E : Election V C) :
    (∃ W : Finset C, E.EJRPlus W ∧ E.UQ W ∧ W.card ≤ E.k) ∧
      ((∃ W : Finset C, E.EJRPlus W ∧ E.JUQ W ∧ W.card = E.k) ∨
        (∃ W : Finset C, E.EJRPlus W ∧ E.UQ W ∧ E.k ≤ W.card)) := by sorry

end BeyondLowerQuota
