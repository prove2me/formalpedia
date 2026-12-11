-- Prove2me | Theorems.hex_71.hex_fb.Thm_RightEntanglement_sec_2_3_confusability_graph
-- name    : RightEntanglement.sec_2_3_confusability_graph
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:01.027411+00:00
-- url     : https://prove2.me/theorems/71fbe054-90ec-5e6a-bbb3-58344a34acf7
-- title:
--   Section 2.3 (unnumbered) — every finite graph is the confusability graph of a classical channel
-- statement:
--   Every finite simple graph $H$ is the confusability graph of a finite classical channel: there are a finite output set $O$ and conditional probabilities $N(o\mid v)$ on the vertices of $H$ such that distinct $v,w$ are adjacent in $H$ exactly when $N(o\mid v)N(o\mid w)>0$ for some $o$.
--
--   Differences from the source:
--   - encoding: a classical channel → a finite classical channel (finite output type O, `Channel V O`); reason: Section 2.3 works with finite classical channels; the paper's example channel is finite
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 2.3, every finite graph is a confusability graph (unnumbered, PDF 8), p. 8

import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

namespace RightEntanglement

/-- Section 2.3, arXiv:2610.06512v1, p. 8 (unnumbered): every finite graph is the confusability
graph of a (finite) classical channel. -/
theorem sec_2_3_confusability_graph (V : Type) [Fintype V] (H : SimpleGraph V) :
    ∃ (O : Type) (_ : Fintype O) (N : Channel V O), confusabilityGraph N = H := by sorry

end RightEntanglement
