-- Prove2me | Theorems.hex_b3.hex_e5.Thm_PerfCompQPS_soundness_qqqam
-- name    : PerfCompQPS.soundness_qqqam
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:03.925191+00:00
-- url     : https://prove2.me/theorems/b3e5f55b-162b-5bfb-a18f-d8d921de6abe
-- title:
--   Soundness threshold for qq-QAM: qq-QAM[2/3, 1/3] ⊆ qq-QAM[1, s⋆]
-- statement:
--   For every admissible gate set $G$, $\text{qq-QAM}[2/3,1/3]\subseteq\text{qq-QAM}[1,s_\star]$ with $s_\star=\tfrac12\big(1+\tfrac{1+\sqrt2}{\sqrt6}\big)$.
--
--   Differences from the source:
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Soundness threshold s⋆ for qq-QAM (Section 1.1, PDF 3), p. 3

import Definitions.hex_be.hex_81.Def_PerfCompQPS_QQQAM
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Section 1.1 (p. 3): the qq-QAM transformation achieves the same soundness threshold `s⋆`. -/
theorem soundness_qqqam (G : GateSet) (hG : IsAdmissibleGateSet G) :
    QQQAM G (2 / 3) (1 / 3) ⊆ QQQAM G 1 sStar := by sorry

end PerfCompQPS
