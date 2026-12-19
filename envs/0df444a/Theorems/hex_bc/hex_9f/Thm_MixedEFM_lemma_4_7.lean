-- Prove2me | Theorems.hex_bc.hex_9f.Thm_MixedEFM_lemma_4_7
-- name    : MixedEFM.lemma_4_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T17:04:56.063678+00:00
-- url     : https://prove2.me/theorems/bc9f5c59-8251-5dd3-9d86-f5e0ec3815d6
-- title:
--   Lemma 4.7 — Algorithm 4 is an IMWPM execution for its final pairing
-- statement:
--   Let Algorithm 4 run in Case I on an output of Algorithm 2. Every original item lies in exactly one recorded object (so the recorded objects, dummies included, are those of $\tilde J_{\varphi^*}$ for the final pairing), and every recorded round $\mu^t$ is a maximum-weight perfect matching in $H[N,R^t]$, where $R^t$ consists of the objects recorded in rounds $t,\dots,T$; consequently the recorded sequence is an IMWPM execution.
--
--   Differences from the source:
--   - encoding: R^t = J̃_{φ*} minus the objects assigned in rounds before t → objects µ^s_j recorded in rounds s ≥ t, indexed by (round, recipient), dummies as distinct empty objects; reason: the final pairing preserves every recorded object, so these are exactly the objects of R^t.
--   - encoding: the recorded sequence is an execution of IMWPM(H[N, J̃_{φ*}]) → every original item lies in exactly one recorded object, and every round is maximum on its remaining objects; reason: this is what being an IMWPM execution on the full object set means.
-- source:
--   arXiv:2511.04891v2, Lemma 4.7, p. 18

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

namespace MixedEFM

/-- Lemma 4.7 (arXiv:2511.04891v2, p.18): in Case I, the objects recorded by Algorithm 4 are
exactly the objects of `J̃_{φ*}` (every original item lies in exactly one recorded object), and
every recorded round `µ^t` is a maximum-weight perfect matching in `H[N, R^t]`; hence the recorded
sequence is an execution of IMWPM. -/
theorem lemma_4_7 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (input : BundleState Item) (A : Allocation Agent Item)
    (hinput : Algorithm2Output I input)
    (E : Algorithm4Execution I input A) :
    (∀ g : Item, ∃! ti : Fin E.T × Agent, g ∈ E.object ti.1 ti.2) ∧ E.IsIMWPM := by sorry

end MixedEFM
