-- Prove2me | Theorems.hex_87.hex_f4.Thm_LubyRackoff_four_round
-- name    : LubyRackoff.four_round
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:49:49.692526+00:00
-- url     : https://prove2.me/theorems/87f40bf2-cad4-5f11-a6d9-3b04410125ac
-- title:
--   Four Feistel rounds give a strong PRP
-- statement:
--   For every distinguisher $D$ making at most $q$ queries, each to the permutation or to its inverse,
--   $$\mathrm{Adv}^{\mathrm{sprp}}_{\Psi_4}(D)\le\frac{q(q-1)}{N}+\frac{q(q-1)}{2N^2},$$
--   where $\Psi_4=\Psi(f_0,f_1,f_2,f_3)$ has independent uniform round functions, the ideal oracle is a uniform permutation of $G\times G$ with its inverse, and $N=|G|$.
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

namespace LubyRackoff

/-- Luby–Rackoff: the 4-round Feistel network with independent uniform round functions
is a strong pseudorandom permutation. With `N = |G|`, every distinguisher making `q`
forward or inverse queries has advantage at most `q(q-1)/N + q(q-1)/(2N²)`. -/
theorem four_round {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Dist ((G × G) ⊕ (G × G)) (G × G)) (q : ℕ) (hq : D.QueryBounded q) :
    sprpAdv 4 D ≤ (q : ℝ) * (q - 1) / Fintype.card G
      + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2) := by
  sorry

end LubyRackoff
