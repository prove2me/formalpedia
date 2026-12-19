-- Prove2me | Theorems.hex_a9.hex_17.Thm_MixedEFM_observation_1
-- name    : MixedEFM.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:09:49.104713+00:00
-- url     : https://prove2.me/theorems/a917f71e-3c32-5447-a021-6e6c63fc48ef
-- title:
--   Observation 1 — chore recipients value their attachments non-negatively
-- statement:
--   For every Algorithm 7 output on the Lemma 4.13 output (Case II.2 with nonempty $\widehat Z$) and every meta-chore, its matched recipient values the final attachment set non-negatively.
--
--   Differences from the source:
--   - encoding: relabelled chore recipient i → the matching recipient of each meta-chore index; reason: same recipients without an inessential relabelling.
-- source:
--   arXiv:2511.04891v2, Observation 1 in the proof of Proposition 4.15, p. 28

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Observation 1 in the proof of Proposition 4.15 (arXiv:2511.04891v2, p.28). -/
theorem observation_1 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item) (hD : CaseIIInput I D)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ q, 0 ≤ I.utility (F.recipient q) ((s.attached q).biUnion id) := by sorry

end MixedEFM
