-- Prove2me | Theorems.hex_cb.hex_c3.Thm_CityEM_main
-- name    : CityEM.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:43.083355+00:00
-- url     : https://prove2.me/theorems/cbc38c4e-8fba-574b-8d2c-7c17237e7e1b
-- title:
--   Even–Mansour: security and tightness
-- statement:
--   (1) For every finite abelian group $X$ with $N=|X|$ and every deterministic adaptive distinguisher making at most $q_e$ construction and $q_p$ public-permutation queries (both two-sided), the advantage against two-key Even–Mansour $E(x)=P(x+k_1)+k_2$ and against single-key Even–Mansour ($k_1=k_2$) is at most $2q_eq_p/N$, in the random-permutation model. (2) On $n$-bit blocks $X=(\mathbb Z/2)^n$, for all $i,j$ with $i+j\ge 2$ and $i+j+3 \le n$, some distinguisher with at most $2\cdot2^j+1$ construction and $2\cdot 2^i+1$ permutation queries has advantage at least $2^{i+j}/2^{n+1}$ against both variants.
-- source:
--   Even–Mansour, J. Cryptology 10(3) 1997, https://doi.org/10.1007/s001459900025

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

/-- Even–Mansour security in the random-permutation model: both the two-key and the
single-key cipher are strong PRPs with advantage at most `2·qe·qp / |X|`, and this is
tight up to a constant factor on `n`-bit blocks. -/
theorem main :
    (∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        (D : LubyRackoff.Dist (Query X) X) (qe qp : ℕ), QueryBounded D qe qp →
        emAdv D ≤ 2 * qe * qp / Fintype.card X ∧
        emAdv1 D ≤ 2 * qe * qp / Fintype.card X) ∧
    (∀ n i j : ℕ, 2 ≤ i + j → i + j + 3 ≤ n →
      ∃ D : LubyRackoff.Dist (Query (Fin n → ZMod 2)) (Fin n → ZMod 2),
        QueryBounded D (2 * 2 ^ j + 1) (2 * 2 ^ i + 1) ∧
        (2 : ℝ) ^ (i + j) / 2 ^ (n + 1) ≤ emAdv D ∧
        (2 : ℝ) ^ (i + j) / 2 ^ (n + 1) ≤ emAdv1 D) := by
  sorry

end CityEM
