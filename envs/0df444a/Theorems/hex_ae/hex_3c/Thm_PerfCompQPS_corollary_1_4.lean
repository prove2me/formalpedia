-- Prove2me | Theorems.hex_ae.hex_3c.Thm_PerfCompQPS_corollary_1_4
-- name    : PerfCompQPS.corollary_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:18.691628+00:00
-- url     : https://prove2.me/theorems/ae3cdabb-4bd0-5ba4-bae2-d8499e384165
-- title:
--   Corollary 1.4: QAM^𝒢 = QAM^𝒢₁ over 𝒢 = {H, X, Toffoli, S}
-- statement:
--   Over $\mathcal G=\{H,X,\mathrm{Toffoli},S\}$: $\mathrm{QAM}_{\mathcal G}(2/3,1/3)=\mathrm{QAM}_{\mathcal G}(1,1/3)$, that is $\mathrm{QAM}^{\mathcal G}=\mathrm{QAM}^{\mathcal G}_1$.
--
--   Differences from the source:
--   - reading: QAM^𝒢 (defined in words, p. 2: classical public coins) → QAMClass: uniformly random y ∈ {0,1}^{r(|x|)}, then a quantum proof seeing y, verifier V_{x,y} over 𝒢; acceptance averaged over y; reason: the standard definition of [MW05, KLN19], which the paper cites for the lifting argument
--   - reading: QAM^𝒢_1 (subscript 1, p. 2) → QAMClass Gq 1 (1/3), and QAM^𝒢 = QAMClass Gq (2/3) (1/3); reason: perfect completeness with constant soundness error; 1/3 as for the other classes
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Corollary 1.4, p. 3

import Definitions.hex_d4.hex_2b.Def_PerfCompQPS_QAMQCMA

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Corollary 1.4 (p. 3): `QAM^𝒢 = QAM^𝒢₁` over `𝒢 = {H, X, Toffoli, S}`, read as
`QAM_𝒢(2/3, 1/3) = QAM_𝒢(1, 1/3)`. -/
theorem corollary_1_4 : QAMClass Gq (2 / 3) (1 / 3) = QAMClass Gq 1 (1 / 3) := by sorry

end PerfCompQPS
