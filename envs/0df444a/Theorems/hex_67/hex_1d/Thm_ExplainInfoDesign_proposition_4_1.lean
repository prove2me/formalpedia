-- Prove2me | Theorems.hex_67.hex_1d.Thm_ExplainInfoDesign_proposition_4_1
-- name    : ExplainInfoDesign.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:05.824152+00:00
-- url     : https://prove2.me/theorems/671dbe22-ced0-5587-8e0d-e72d9829b5d1
-- title:
--   Proposition 4.1 — for m = 2, Example 4.1 has OPT_I(2) = 1 and OPT^rect_I(2) = 0
-- statement:
--   **Proposition 4.1.** In the $(m=2)$-dimensional case, there exists an information design instance $\mathcal I=(F,u)$ such that $\mathrm{PoE}^{\mathrm{rect}}(\mathcal I,K=2)=0$.
--
--   Formally, for Example 4.1 (prior $\frac14$ at $(0,0),(0,0.5),(1,0.5),(1,1)$; $u=1$ at $(0.5,0.25)$ and $(0.5,0.75)$): $\mathrm{OPT}_{\mathcal I}(2)=1$ and $\mathrm{OPT}^{\mathrm{rect}}_{\mathcal I}(2)=0$, as in the paper's proof.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
--   - encoding: ∃ I with PoE^rect(I, 2) = 0 → for Example 4.1, OPT_I(2) = 1 and OPT^rect_I(2) = 0; reason: the paper's instance and proof; the ratio 0/1 is 0
--   - reading: K-rectangular policy for a discrete prior → a genuine partition of [0,1]^m into at most K boxes, without randomization on box boundaries; reason: with boundary randomization the statement is false: the cut y = 1/2 sending (1, 0.5) below and (0, 0.5) above induces (0.5, 0.25) and (0.5, 0.75), utility 1
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Proposition 4.1, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
import Definitions.hex_29.hex_1a.Def_ExplainInfoDesign_Example41
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Proposition 4.1** (arXiv:2508.14196v4, p. 21). In the `(m = 2)`-dimensional case there is an
instance `I = (F, u)` with `PoE^rect(I, K = 2) = 0`: for Example 4.1, `OPT_I(2) = 1` and
`OPT^rect_I(2) = 0`. -/
theorem proposition_4_1 :
    OPT ex41Prior ex41Util 2 = 1 ∧ OPTrect ex41Prior ex41Util 2 = 0 := by sorry

end ExplainInfoDesign
