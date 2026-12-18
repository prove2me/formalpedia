-- Prove2me | Theorems.hex_86.hex_98.Thm_DemandTypeContracts_proposition_3_4
-- name    : DemandTypeContracts.proposition_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:38.153212+00:00
-- url     : https://prove2.me/theorems/8698dc38-36da-53de-8b89-37e0df12cb84
-- title:
--   Proposition 3.4 (corrected: nonzero normals, monotone functions)
-- statement:
--   Within the monotone nonnegative set functions, ASC is the exact demand-type family of the nonzero ternary vectors that are same-sign or have exactly one positive and exactly one negative coordinate.
--
--   Differences from the source:
--   - correction: the printed condition (1) includes the zero vector → the cover contains only nonzero vectors; reason: 0 is never normal to a facet (boundary convention; V(f1) on p. 12 and the minimality proofs use only nonzero vectors)
--   - correction: exactness among all set functions f : 2^[n] → R≥0 → exactness among monotone set functions; reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexample: n = 3, f(∅) = 30, f({1,2}) = f({3}) = 20 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is ASC, GSC+ and gross complements, but at p = (−6,−6,−12) exactly {1,2} and {3} are demanded, so (1,1,−1) ∈ V(f)
-- source:
--   arXiv:2604.15125v1, Proposition 3.4, p. 15

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Proposition 3.4, p. 15; exactness is within the paper's monotone
set functions (p. 7), since the ASC condition quantifies over `p ≥ 0` only. -/
theorem proposition_3_4 : IsMonotoneExactCoverFamily ascClass ascCover := by sorry

end DemandTypeContracts
