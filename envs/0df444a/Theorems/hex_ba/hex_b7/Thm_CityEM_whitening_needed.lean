-- Prove2me | Theorems.hex_ba.hex_b7.Thm_CityEM_whitening_needed
-- name    : CityEM.whitening_needed
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:43.380307+00:00
-- url     : https://prove2.me/theorems/bab7d505-c021-575c-8649-d5f7341ec642
-- title:
--   Both whitening keys are needed
-- statement:
--   Let $X$ be a finite abelian group with $N=|X|\ge 2$. If either key of the Even–Mansour cipher is removed, i.e. $E(x)=P(x+k)$ or $E(x)=P(x)+k$ with $k$ uniform, then there is a distinguisher making at most $2$ construction queries and at most $2$ public-permutation queries whose advantage is at least $$1-\frac{1}{N-1}.$$ Both statements are asserted.
-- source:
--   Even–Mansour, J. Cryptology 10(3) 1997, https://doi.org/10.1007/s001459900025, discussion of the necessity of both keys

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

/-- Both whitening keys are needed: dropping either one (`k₂ = 0` or `k₁ = 0`) gives a
cipher that two construction queries and two permutation queries distinguish with
advantage at least `1 - 1/(|X| - 1)`. -/
theorem whitening_needed {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) :
    (∃ D : LubyRackoff.Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (k, 0)) D) ∧
    (∃ D : LubyRackoff.Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (0, k)) D) := by
  sorry

end CityEM
