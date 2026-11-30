-- Prove2me | Theorems.hex_d1.hex_6b.Thm_TVLabelHiding_hidingLoss_eq_jointTV_sub_outputTV
-- name    : TVLabelHiding.hidingLoss_eq_jointTV_sub_outputTV
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T10:51:48.546257+00:00
-- url     : https://prove2.me/theorems/d16ba600-a109-555a-9041-1fd35897ef61
-- title:
--   Total-variation loss from hiding a finite group label
-- statement:
--   Let $G$ and $X$ be finite sets, and let $P,Q$ be probability distributions on $G\times X$. Let $P_X,Q_X$ denote the output marginals. For each $x\in X$, put $p_x=\sum_{g\in G}\max(P(g,x)-Q(g,x),0)$ and $n_x=\sum_{g\in G}\max(Q(g,x)-P(g,x),0)$. Using half the $L^1$ distance for total variation,
--
--   $$d_{\mathrm{TV}}(P,Q)-d_{\mathrm{TV}}(P_X,Q_X)=\sum_{x\in X}\min(p_x,n_x).$$
--
--   Thus the loss from hiding the label is exactly the cancellation of positive and negative groupwise differences. The group-label marginals of $P$ and $Q$ need not agree.
-- source:
--   TradeCatLabs research event P05:v2:20261129T121900Z:01, Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_c4.hex_26.Def_T69TVLabelHiding

theorem TVLabelHiding.hidingLoss_eq_jointTV_sub_outputTV {G X : Type*} [Fintype G] [Fintype X] (P Q : G → X → ℝ) (hP : TVLabelHiding.IsJointProbability P) (hQ : TVLabelHiding.IsJointProbability Q) : TVLabelHiding.hidingLoss P Q = TVLabelHiding.jointTV P Q - TVLabelHiding.outputTV P Q := by sorry
