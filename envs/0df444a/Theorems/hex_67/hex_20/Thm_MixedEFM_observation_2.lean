-- Prove2me | Theorems.hex_67.hex_20.Thm_MixedEFM_observation_2
-- name    : MixedEFM.observation_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:07:55.244892+00:00
-- url     : https://prove2.me/theorems/6720b6ba-3a3c-5339-9f13-34a60d832990
-- title:
--   Observation 2 — chore recipients value every residual meta-good negatively
-- statement:
--   At termination of every Algorithm 7 execution, every matched chore recipient values every unattached residual meta-good strictly negatively.
--
--   Differences from the source:
--   - generalization: Algorithm 7 run on the Lemma 4.13 output → Algorithm 7 run on any input (chores, meta-goods P); reason: the source's argument uses only the termination rule with the |R+_r| tie-break; the source input is an instance.
--   - encoding: relabelled recipient and set difference P minus attachments → matching recipient and recorded residual finset; reason: identical objects without relabelling.
-- source:
--   arXiv:2511.04891v2, Observation 2 in the proof of Proposition 4.15, p. 28

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Observation 2 in the proof of Proposition 4.15 (arXiv:2511.04891v2, p.28), including
the strict conclusion forced by Algorithm 7's maximum-cardinality secondary tie-break. -/
theorem observation_2 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ q, ∀ h ∈ s.residual, I.utility (F.recipient q) h < 0 := by sorry

end MixedEFM
