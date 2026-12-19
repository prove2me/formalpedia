-- Prove2me | Theorems.hex_aa.hex_59.Thm_MixedEFM_observation_3
-- name    : MixedEFM.observation_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:03:09.782791+00:00
-- url     : https://prove2.me/theorems/aa59bbd0-fcb7-5f50-a666-73fe6391a087
-- title:
--   Observation 3 — every constructed meta-chore is strictly negative
-- statement:
--   For every Algorithm 7 output on the Lemma 4.13 output (Case II.2 with nonempty $\widehat Z$), every agent values every constructed bundle $\{c_q\}\cup S^*_q$ strictly negatively.
--
--   Differences from the source:
--   - encoding: A_i = {c_i} ∪ S*_i after relabelling → the bundle of meta-chore q in the output state; reason: same bundle without relabelling.
-- source:
--   arXiv:2511.04891v2, Observation 3 in the proof of Proposition 4.15, p. 28

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Observation 3 in the proof of Proposition 4.15 (arXiv:2511.04891v2, p.28): every agent
values every output meta-chore `c_q ∘ S*_q` of Algorithm 7, run on the Lemma 4.13 output,
strictly negatively. -/
theorem observation_3 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item) (hD : CaseIIInput I D)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ r q, I.utility r (s.bundle D q) < 0 := by sorry

end MixedEFM
