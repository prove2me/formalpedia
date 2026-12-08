-- Prove2me | Theorems.hex_92.hex_cd.Thm_CityPairing_bgls_agg
-- name    : CityPairing.bgls_agg
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:24.089025+00:00
-- url     : https://prove2.me/theorems/92cdb6c6-a7c8-57d8-b55e-83be5fab5882
-- title:
--   BGLS aggregate signatures in the aggregate chosen-key model under CDH
-- statement:
--   For every forger $F$ making at most $q_S$ signing queries under the challenge key and aggregating its target message with at most $n$ further signers whose keys it chooses ($N=n+1$ signers, pairwise distinct messages): $$\mathrm{Adv}^{\mathrm{agg}}(F)\le e\,(q_S+N)\cdot\mathrm{Adv}^{\mathrm{cdh}}(\mathrm{aggRed}(q_S+N,q_S,F)),$$ where $\mathrm{aggRed}$ is the fixed reduction that simulates as $\mathrm{blsRed}$ and outputs $\sigma-r(m_1)X-\sum_i r(m_i)\,pk_i$.
-- source:
--   D. Boneh, C. Gentry, B. Lynn, H. Shacham, Aggregate and Verifiably Encrypted Signatures from Bilinear Maps, EUROCRYPT 2003, https://eprint.iacr.org/2002/175

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BGLS aggregate signatures are secure in the aggregate chosen-key model under CDH
(BGLS03 Theorem 3.2).** For every forger `F` making at most `qS` signing queries and
aggregating its target with at most `n` further signers of its choice (so `N = n + 1`
signers in all, on pairwise distinct messages), the forgery probability is at most
`e · (qS + N)` times the CDH advantage of the fixed reduction `aggRed B (qS + N) qS F`. -/
theorem bgls_agg {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    {M : Type} [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (n qS : ℕ)
    (F : OAdv G (M ⊕ M) G (AggOut G M)) :
    advAgg B true n qS F ≤
      Real.exp 1 * (qS + n + 1) * advCDH B (aggRed B (qS + n + 1) qS F) := by sorry

end CityPairing
