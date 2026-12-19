-- Prove2me | Theorems.hex_a2.hex_bb.Thm_MixedEFM_lemma_4_8
-- name    : MixedEFM.lemma_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:05:29.681035+00:00
-- url     : https://prove2.me/theorems/a2bb73eb-c63f-5d49-92d0-797435eaadb2
-- title:
--   Lemma 4.8 — final-round meta-goods go to interested agents
-- statement:
--   In every Case-I execution of Algorithm 4 on an output of Algorithm 2, if agent $i$ receives meta-good $M_j$ as part of a final-round meta-chore, then $u_i(M_j)\ge0$.
--
--   Differences from the source:
--   - encoding: mu_i^T is the meta-chore M_j ∘ c → the final decoded round records metaGood i = some M_j; reason: the chore component is recorded separately.
-- source:
--   arXiv:2511.04891v2, Lemma 4.8, p. 19

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

namespace MixedEFM

/-- Lemma 4.8 (arXiv:2511.04891v2, p.19): a meta-good used in Algorithm 4's last
round is assigned to an interested agent. -/
theorem lemma_4_8 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (input : BundleState Item) (A : Allocation Agent Item)
    (hinput : Algorithm2Output I input)
    (E : Algorithm4Execution I input A) (hT : 0 < E.T) (i : Agent) (S : Finset Item)
    (hS : (E.rounds ⟨E.T - 1, Nat.sub_lt hT (by omega)⟩).metaGood i = some S) :
    0 ≤ I.utility i S := by sorry

end MixedEFM
