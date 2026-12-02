-- Prove2me | Theorems.hex_92.hex_55.Thm_CityDMO_no_statistical
-- name    : CityDMO.no_statistical
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:40.70866+00:00
-- url     : https://prove2.me/theorems/9255c633-adae-5230-8609-7b690c0ec6be
-- title:
--   Short-answer PIR is not statistically private
-- statement:
--   Let $P$ be a perfectly correct PIR for $n$-bit databases with $\ell$-bit answers. Then there is a (computationally unbounded) distinguisher $D$ on pairs and queries with
--   $$\delta(n,\ell)\le\mathrm{advPIR}(D).$$
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **A PIR with short answers is not statistically private.** If the PIR is perfectly correct,
some (computationally unbounded) distinguisher tells a query for `i` from a query for `j`, on a
random pair `(i, j)` of distinct indices, with advantage at least `δ(n, ℓ)`. -/
theorem no_statistical {n ℓ : ℕ} (P : PIR n ℓ) (hP : P.Correct) :
    ∃ D : Dist (Pair n × P.Q), δ n ℓ ≤ advPIR P D := by sorry

end CityDMO
