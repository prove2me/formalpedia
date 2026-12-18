-- Prove2me | Theorems.hex_d3.hex_2e.Thm_ChoresWMMS_claim_9
-- name    : ChoresWMMS.claim_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:39.835652+00:00
-- url     : https://prove2.me/theorems/d32ec866-d733-5064-980a-22fe4e58a733
-- title:
--   Claim 9 — rounding weights up at most doubles WMMS
-- statement:
--   For every valid instance $I$ and agent $i$, if every weight is rounded up to $w'_j=w_1/2^p$ with $p=\lfloor\log_{1/2}(w_j/w_1)\rfloor$ ($w_1$ the largest weight), then $\mathrm{WMMS}_i(I_1)\le 2\,\mathrm{WMMS}_i(I)$.
--
--   Differences from the source:
--   - generalization: weights sorted w_1 ≥ ⋯ ≥ w_n, normalized; w_1 the first weight → any positive weights in any order; w_1 is the largest weight (wmax); reason: for sorted weights wmax = w_1, so the paper's case is the special case
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Claim 9 (proof of Theorem 1), p. 26

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

/-- Claim 9 (arXiv:2510.06581v2, p. 26): rounding every weight up to `w_1/2^p`
(`I → I₁`) at most doubles each agent's WMMS: `WMMS_i(I₁) ≤ 2 WMMS_i(I)`. -/
theorem claim_9 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) :
    WMMS (roundWeights I) i ≤ 2 * WMMS I i := by sorry

end ChoresWMMS
