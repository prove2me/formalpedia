-- Prove2me | Theorems.hex_c0.hex_b2.Thm_PerfCompQPS_theorem_1_2
-- name    : PerfCompQPS.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:46.961481+00:00
-- url     : https://prove2.me/theorems/c0b24c70-20f7-5e47-ba94-c4814d130b30
-- title:
--   Theorem 1.2: qq-QAM = qq-QAM₁ — quantum-public-coin two-message proofs achieve perfect completeness
-- statement:
--   For every admissible gate set $G$: $\text{qq-QAM}[2/3,1/3]=\text{qq-QAM}[1,1/3]$, that is $\text{qq-QAM}=\text{qq-QAM}_1$.
--
--   Differences from the source:
--   - reading: qq-QAM_1 (subscript 1, p. 2) → QQQAM G 1 (1/3), and qq-QAM = QQQAM G (2/3) (1/3); reason: p. 3 reduces the soundness s⋆ to 1/3 by [KLN19, Lemma 3.4]; the explicit s⋆ is the milestone soundness_qqqam
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Theorem 1.2, p. 3

import Definitions.hex_be.hex_81.Def_PerfCompQPS_QQQAM
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Theorem 1.2 (p. 3): `qq-QAM = qq-QAM₁`, read as `qq-QAM[2/3, 1/3] = qq-QAM[1, 1/3]`, for every
admissible gate set `G`. -/
theorem theorem_1_2 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    QQQAM G (2 / 3) (1 / 3) = QQQAM G 1 (1 / 3) := by sorry

end PerfCompQPS
