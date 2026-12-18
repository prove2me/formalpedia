-- Prove2me | Theorems.hex_71.hex_54.Thm_DemandTypeContracts_lemma_D_4
-- name    : DemandTypeContracts.lemma_D_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:32.060676+00:00
-- url     : https://prove2.me/theorems/7154d2b3-5d40-5a03-bb1a-fce83a6d8eff
-- title:
--   Lemma D.4 (corrected: nonzero normals, monotone functions)
-- statement:
--   The nonzero same-sign ternary vectors form the minimal demand-cover family of the monotone gross-complements functions.
--
--   Differences from the source:
--   - correction: the printed coordinate description includes 0 → the cover contains only nonzero vectors; reason: 0 is never normal to a facet and the construction uses a nonempty support
--   - correction: the class of gross complements functions f : 2^[n] → R≥0 → the monotone gross complements functions; reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexample: n = 3, f(∅) = 30, f({1,2}) = f({3}) = 20 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is ASC, GSC+ and gross complements, but at p = (−6,−6,−12) exactly {1,2} and {3} are demanded, so (1,1,−1) ∈ V(f)
-- source:
--   arXiv:2604.15125v1, Lemma D.4, p. 29

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma D.4, p. 29. -/
theorem lemma_D_4 : IsMinimalCoverFamily grossComplementsClass gcCover := by sorry

end DemandTypeContracts
