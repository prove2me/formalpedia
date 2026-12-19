-- Prove2me | Theorems.hex_ae.hex_dc.Thm_MixedEFM_lemma_4_14
-- name    : MixedEFM.lemma_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:03:14.206177+00:00
-- url     : https://prove2.me/theorems/aedccd53-d267-582e-87ac-c74acaa61eea
-- title:
--   Lemma 4.14 — non-negative attachment utility
-- statement:
--   At every state reachable by Algorithm 7 run on the Lemma 4.13 output (Case II.2 with nonempty $\widehat Z$), every maximum-weight matching gives each meta-chore to an agent who values its entire attachment set non-negatively.
--
--   Differences from the source:
--   - encoding: every stage of Algorithm 7 → every state reachable under the explicit Algorithm 7 transition relation; reason: same free choices and tie-breaks.
-- source:
--   arXiv:2511.04891v2, Lemma 4.14, p. 28 (proof pp. 33-35)

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Lemma 4.14 (arXiv:2511.04891v2, p.28): at every state of Algorithm 7 run on the
Lemma 4.13 output (Case II.2, `Ẑ ≠ ∅`),
every maximum-weight matching assigns each meta-chore to an agent who values its attachments
non-negatively. -/
theorem lemma_4_14 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item) (hD : CaseIIInput I D)
    (s : ExpansionState Agent Item D)
    (hreach : Relation.ReflTransGen (ExpansionStep I D)
      (⟨fun _ => ∅, D.P⟩ : ExpansionState Agent Item D) s)
    (F : CoverMatching D.k Agent) (hF : IsMaximumMatching (s.weights I D) F) (q : Fin D.k) :
    0 ≤ I.utility (F.recipient q) ((s.attached q).biUnion id) := by sorry

end MixedEFM
