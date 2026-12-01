-- Prove2me | Theorems.hex_c0.hex_47.Thm_CityEM_two_key
-- name    : CityEM.two_key
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:43.018497+00:00
-- url     : https://prove2.me/theorems/c0479f83-d94c-5219-8afb-41bc8524eccb
-- title:
--   Two-key Even–Mansour is a strong PRP
-- statement:
--   Let $X$ be a finite abelian group with $N=|X|$. With independent uniform keys $k_1,k_2 \in X$ and a uniform public permutation $P$ of $X$, the Even–Mansour cipher $E(x) = P(x+k_1)+k_2$ is indistinguishable from a uniform permutation $\pi$ independent of $P$: every deterministic adaptive distinguisher with two-sided access to the construction ($\le q_e$ queries) and to $P$ ($\le q_p$ queries) has advantage at most $$\frac{2\,q_e\,q_p}{N}.$$
-- source:
--   Even–Mansour, J. Cryptology 10(3) 1997, https://doi.org/10.1007/s001459900025, Theorem 1 (with the H-coefficient bound of Chen–Steinberger, https://eprint.iacr.org/2013/222)

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

/-- Even–Mansour with two independent uniform keys is a strong PRP in the
random-permutation model: advantage at most `2·qe·qp / |X|`. -/
theorem two_key {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (D : LubyRackoff.Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    emAdv D ≤ 2 * qe * qp / Fintype.card X := by
  sorry

end CityEM
