-- Prove2me | Theorems.hex_70.hex_f2.Thm_QuantileDisclosure_lemma_D_1
-- name    : QuantileDisclosure.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:39.385803+00:00
-- url     : https://prove2.me/theorems/70f2b90e-f8dd-5983-baa1-d0ea33c29044
-- title:
--   Lemma D.1 (corrected: domain of lambda) — monotonicity and endpoints of Lambda
-- statement:
--   For every $K\ge1$, $\Lambda_K$ is continuous and strictly increasing on $(1,\infty)$, $\Lambda_K(1)=0$, and $\Lambda_K(\Gamma)\to\infty$.
--
--   Differences from the source:
--   - correction: $\lambda_\Gamma$ declared only for $z\in[0,1]$ → the same formula on $z\ge0$; reason: the iterates in this lemma exceed one and tend to infinity
-- source:
--   arXiv:2602.01066v1, Lemma D.1, p. 41 (PDF 41)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

open Filter Set

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma D.1 (p. 41). -/
theorem lemma_D_1 (K : ℕ) (hK : 0 < K) :
    ContinuousOn (Lambda K) (Set.Ioi 1) ∧
      StrictMonoOn (Lambda K) (Set.Ioi 1) ∧
      Lambda K 1 = 0 ∧
      Tendsto (Lambda K) atTop atTop := by sorry

end QuantileDisclosure
