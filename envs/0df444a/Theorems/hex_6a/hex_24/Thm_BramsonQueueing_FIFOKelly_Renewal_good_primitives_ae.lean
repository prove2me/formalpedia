-- Prove2me | Theorems.hex_6a.hex_24.Thm_BramsonQueueing_FIFOKelly_Renewal_good_primitives_ae
-- name    : BramsonQueueing.FIFOKelly.Renewal.good_primitives_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:12.952607+00:00
-- url     : https://prove2.me/theorems/6a2495d8-0ffb-5d05-aadb-6ba11e11f632
-- title:
--   Almost every sample point has good primitives
-- statement:
--   For every HL queueing network whose primitives have the declared laws (independent i.i.d. interarrival, service and routing sequences with the given means and routing probabilities), almost every sample point belongs to the good set $G$ of (4.70): all primitive draws are positive (interarrival draws for active classes), routing draws are valid codes, and the strong laws
--   $$\frac1n\sum_{i<n}\xi_k(i)\to\alpha_k^{-1},\qquad \frac1n\sum_{i<n}\eta_k(i)\to m_k,\qquad \frac1n\Phi^k_\ell(n)\to P_{k\ell}$$
--   hold for all classes. This is the statement $P(G)=1$ following (4.70).
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.3, the set G of (4.70), printed p. 110 (PDF 118)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Renewal.good_primitives_ae {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) :
    ∀ᵐ ω ∂N.process.probability, GoodPrimitives N.parameters N.primitives ω := by sorry

end BramsonQueueing.FIFOKelly
